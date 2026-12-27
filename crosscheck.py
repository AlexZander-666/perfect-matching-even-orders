"""Check the display table, recurrence, exact bounds and a small original-subset control."""
from pathlib import Path
import re
from subprocess import check_output
from fractions import Fraction
from itertools import combinations
from count41 import arm,tree,three,rooted,gap
from first_check import param

def check(ok,label):
    if not ok: raise ArithmeticError(label)

def raw_small(v):
    n,edges=tree(v)
    pairs=[(1<<i)|(1<<j) for i,j in edges]
    m=n//2
    return tuple(sum(all((mask & x)!=x for x in pairs)
                     for mask in (sum(1<<i for i in S) for S in combinations(range(n),size)))
                 for size in [m,m-1,m-2])

def main():
    base=Path(__file__).resolve().parent
    pdf=check_output(['pdftotext','-layout',str(base/'paper/proof.pdf'),'-'],text=True)
    source=(base/'paper/proof.tex').read_text()
    lean=(base/'proof/Period.lean').read_text()
    for v in [(0,)*5,(0,0,0,0,1)]:
        z=raw_small(v)
        check(z==rooted(tree(v))==three(v),('raw sets',v))
        print('literal subset enumeration',v,z)
    check(Fraction(5,2)*Fraction(33,32)**2+6*Fraction(33,32)==Fraction(18117,2048)<9,'B1')
    rows=(base/'first_check.log').read_text().splitlines()
    for m in range(33,47):
        p,j=divmod(m-12,7)
        v=param(p,j)
        a,b,c,d,e=v
        check(b==p==d and c==p+1 and a+e==4*p+6+j and m==sum(v)+5,'size')
        t=three(v)
        # Re-root at the far vertex of the last path, not at the original root.
        check(t==rooted(tree(v),2*m-1) and gap(t)>0,('independent DP',v))
        A,B,C=t
        check(any(s.startswith('\t'.join(map(str,(m,p,j,*v,*t,*t,gap(t))))+'\t') for s in rows),'log')
        u,y,w=1<<a,1<<p,1<<e
        h,z=arm(a,p);f,g=arm(e,p)
        check(A==h[0]*f[0]+2*y**3,'A')
        check(B==(c+2*y)*h[0]*f[0]+h[1]*f[0]+h[0]*f[1]+c*y**3+2*y**2*(z[1]+g[1]),'B')
        check(C>=2*y*z[1]*g[1]>=8*u*w*y**3,'C')
        check(2*h[1]==4*u*y+(2*p+2+a)*u+2*a+2*p+(2*a+2+p)*y,'H1')
        if p==3:
            data=[str(m),f'({a},{e})',*map(str,t),str(gap(t))]
            check(('&'.join(data)+'\\\\') in source,('tex',m))
            check(any(s.split()==data for s in pdf.splitlines()),('PDF',m))
            check(f'counts 3 {j} = ⟨{A}, {B}, {C}⟩' in lean,('period',m))
        else:
            check(gap(t)>=(8*y-121)*(u*w*y)**2>0,('margin',m))
        print('OK',m,v,t,gap(t))
    check(len([t for t in pdf.split('\f') if t.strip()])==4,'page count')
    check('Comparison with earlier bounds' in pdf.split('\f')[3] and '200052736' in pdf,'comparison page')
    check('由BowenZuo提供思路、决策和方法，AI负责撰写代码等工作。' in re.sub(r'\s','',pdf),'note')
    print('PASS two raw controls, 14 re-rooted checks, 7 PDF/TeX/Lean rows, exact constants')
if __name__=='__main__': main()
