"""Fresh single-thread local build and per-module kernel replay. Reads locked dependencies."""
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import resource
import shutil
import subprocess
import tempfile
import time

MODULES='Statement Bridge Matching Counting Profiles Triple Period Arm Center Main Audit'.split()
ROOT=Path(__file__).resolve().parent
LOCK=('lean-toolchain','lakefile.toml','lake-manifest.json')
ALLOWED={'propext','Classical.choice','Quot.sound'}
def require(ok,message):
    if not ok: raise ValueError(message)
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def audit(text,names):
    rows=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$",text,re.M)
    require(names and len(set(names))==len(names),'missing or duplicate audit requests')
    require([name for name,_ in rows]==names,'incomplete, extra or out-of-order reports')
    for name,raw in rows:
        used={item.strip() for item in raw.split(',') if item.strip()}
        require(used<=ALLOWED,(name,used-ALLOWED))
    require('Tail41.all_orders_explicit' in names,'missing original target')
def inventory(root, requests):
    # Restricted syntax of this pinned project, checked against both audit lists.
    expected=[]
    for mod in MODULES[:-1]:
        ns=[]
        for line in (root/(mod+'.lean')).read_text().splitlines():
            if line.startswith('namespace '): ns.append(line.split()[1])
            if line.startswith('end ') and ns and line.split()[1]==ns[-1]: ns.pop()
            mark=re.match(r"^(?:noncomputable )?(?:def|abbrev|structure|theorem) ([^\s:(]+)",line)
            if mark: expected.append('.'.join(ns+[mark[1]]))
        require(not ns, ('open namespace',mod,ns))
    require(len(expected)==174 and len(set(expected))==174, 'source declaration count')
    for cmd in ['#check','#print axioms']:
        got=re.findall('^'+cmd+r' (\S+)\s*$',requests,re.M)
        require(got==expected,'incomplete source inventory '+cmd)
    return expected

def controls():
    n=['Tail41.all_orders_explicit']
    s="'Tail41.all_orders_explicit' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
    audit(s,n)
    for item in [s.replace('Quot.sound','sorryAx'),s[:-2],s+s,'',s.replace('explicit','other')]:
        try: audit(item,n)
        except ValueError: continue
        raise ValueError('accepted an invalid audit control')
    print('audit controls: 1 valid, 5 invalid including multi-line extra axiom, correctly distinguished')
def run():
    ap=argparse.ArgumentParser()
    ap.add_argument('--packages',type=Path,required=True,help='locked, built Mathlib package directory')
    ap.add_argument('--bin',type=Path,required=True,help='bin directory of Lean 4.33.1')
    args=ap.parse_args()
    pkg=args.packages.resolve(strict=True)
    lean=args.bin.resolve(strict=True)/'lean'
    checker=lean.with_name('leanchecker')
    started=time.monotonic()
    print('start',dt.datetime.now(dt.timezone.utc).isoformat(),platform.machine(),platform.system(),
          'python',platform.python_version(),flush=True)
    controls()
    requests=(ROOT/'Audit.lean').read_text()
    names=inventory(ROOT,requests)
    short='\n'.join(line for line in requests.splitlines() if not line.endswith(' '+names[0]))
    try: inventory(ROOT,short)
    except ValueError as err: require('incomplete source inventory' in str(err),err)
    else: raise ValueError('synchronous omission undetected')
    print('PASS source inventory and synchronous omission control')
    files=[m+'.lean' for m in MODULES]+list(LOCK)+['verify.py','tests/Control.lean']
    expected={f:digest(ROOT/f) for f in files}
    print('source',json.dumps(expected,sort_keys=True),flush=True)
    lock=json.loads((ROOT/'lake-manifest.json').read_text())
    dirs=[]
    env=dict(os.environ,LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',
             GIT_OPTIONAL_LOCKS='0',PYTHONDONTWRITEBYTECODE='1')
    for k in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTS','LEAN_PLUGIN_PATH']:
        env.pop(k,None)
    for entry in lock['packages']:
        d=pkg/entry['name']
        require(entry['type']=='git',d)
        def git(*a):
            return subprocess.check_output(['git','--no-optional-locks','-C',str(d),*a],
                                            env=env,text=True).strip()
        rev=git('rev-parse','HEAD')
        require(rev==entry['rev'],('bad revision',d,rev))
        require(not git('status','--porcelain','--untracked-files=no'),('modified dependency',d))
        print('dependency',entry['name'],rev)
        lib=d/'.lake/build/lib/lean'
        if lib.is_dir(): dirs.append(str(lib))
    print('packages read only:',pkg,flush=True)
    with tempfile.TemporaryDirectory(prefix='recheck-',dir=ROOT) as work:
        work=Path(work)
        (work/'tests').mkdir()
        for f in files:
            shutil.copyfile(ROOT/f,work/f)
            require(digest(work/f)==expected[f],f)
        out=work/'build'
        out.mkdir()
        require(not any(out.iterdir()),'object directory not empty')
        env['TMPDIR']=str(work)
        env['LEAN_PATH']=os.pathsep.join([str(out),*dirs])
        def call(*cmd,expected=None):
            ts=time.monotonic()
            r=subprocess.run(list(map(str,cmd)),cwd=work,env=env,text=True,stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
            print('$',*cmd,'\nexit',r.returncode,'elapsed',round(time.monotonic()-ts,3),flush=True)
            if r.stdout: print(r.stdout,end='',flush=True)
            if expected is None:
                r.check_returncode()
            else:
                require(r.returncode==1 and r.stdout.count('error:')==1 and expected in r.stdout,
                        ('wrong diagnostic',cmd,expected))
            return r.stdout
        require('version 4.33.1,' in call(lean,'--version'),'unexpected Lean version')
        for mod in MODULES:
            source=mod+'.lean'
            require(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|partial)\b',
                                  (work/source).read_text()),'forbidden term '+mod)
            text=call(lean,'-j1','-DwarningAsError=true','-o','build/'+mod+'.olean',source)
            if mod=='Audit': audit(text,names)
        for mod in MODULES:
            response=call(checker,'--verbose',mod)
            require(response.strip()=='replaying '+mod,('wrong replay',mod))
        sample=(work/'tests/Control.lean').read_text()
        call(lean,'-j1','-DwarningAsError=true','tests/Control.lean')
        invalid=[
            ('lower-threshold','33 ≤ m','32 ≤ m','Type mismatch'),
            ('reverse-sign','^2 < c','^2 > c','Type mismatch'),
            ('different-order','2*m ∧','2*m+2 ∧','Type mismatch'),
            ('square-left-arm','9 3 4 3 10','9 3 4 3 9','is false'),
            ('no-empty-shift',')).shift','))','is false')]
        for case,old,new,needle in invalid:
            require(sample.count(old)==1,('mutation count',case))
            (work/'tests/Mutated.lean').write_text(sample.replace(old,new))
            print('negative control, expected rejection:',case,flush=True)
            call(lean,'-j1','-DwarningAsError=true','tests/Mutated.lean',expected=needle)
        print('PASS valid contract and 5 invalid variants')
        for f in files: require(digest(ROOT/f)==expected[f]==digest(work/f),'changed '+f)
    usage=resource.getrusage(resource.RUSAGE_CHILDREN)
    print('PASS modules',len(MODULES),'including audit; declarations',len(names),'kernel replay',len(MODULES))
    print('wall',round(time.monotonic()-started,3),'child_user',round(usage.ru_utime,3),
          'child_system',round(usage.ru_stime,3),'max_child_rss_kib',usage.ru_maxrss)
    print('end',dt.datetime.now(dt.timezone.utc).isoformat())
if __name__=='__main__':
    run()
