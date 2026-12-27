"""One exact period and boundary checks. State + chooses U, - chooses V, 0 neither."""
import itertools,time,sys
from count41 import ONE,X,central,tree,rooted,three,check,gap,controls,arm,add

def param(p,j):
    assert p>=0 and 0<=j<7
    return 2*p+3+j//2,p,p+1,p,2*p+3+(j+1)//2

def state_bound():
    legal=[]
    for state in itertools.product((1,-1,0),repeat=5):
        if any(state[i]==1 and state[j]==-1 for i,j in [(0,1),(1,2),(3,2),(4,3)]):
            continue
        free=sum(v for v,s,hit in zip((2,1,1,1,2),state,(-1,1,1,1,-1)) if s!=hit)
        legal.append((state.count(0),free,state))
    mx=[max((f,s) for z,f,s in legal if z<=r) for r in range(3)]
    assert [f for f,s in mx]==[4,5,7]
    print('projected legal states',len(legal),'maxima,witnesses',mx)

def line(m):
    p,j=divmod(m-12,7)
    v=param(p,j)
    assert min(v)>=0 and sum(v)==m-5 and m==12+j+7*p
    x=three(v); y=rooted(tree(v))
    assert x==y and gap(x)>0
    aa,bb,cc=x
    a,b,c,d,e=v
    if p>=4:
        h=1<<p; u=1<<a; w=1<<e
        assert aa>=u*w and bb<=11*u*w*h and cc>=8*u*w*h**3
        for n in (a,e):
            lh,lz=arm(n,p)
            assert 32*lh[0]<=33*(1<<n) and lz[1]<=lh[1]<=3*h*(1<<n)
    print(m,p,j,*v,*x,*y,gap(x),max(n.bit_length() for n in x),gap(x).bit_length(),sep='\t')

if __name__=='__main__':
    assert sys.flags.optimize==0
    controls()
    state_bound()
    print('j core ell n pFan mFan t0 m0 first_target first_from_41 bound_m missing_count lead')
    for j in range(7):
        core=5+sum(param(0,j))
        ell=(core+7-1).bit_length()
        n=core+1+ell+1
        old=64*n*n
        m0=core+7*3
        t41=(41-core+6)//7
        assert t41>=4 and m0==33+j
        print(j,core,ell,n,old,core+7*old,0,core,m0,core+7*t41,core+28,max(0,4-t41),1<<(15+2*j))
    print('m p j a b c d e A B C A_DP B_DP C_DP gap maxbits gapbits')
    for start in (33,40):
        cpu=time.process_time_ns();t=time.perf_counter_ns()
        for m in range(start,start+7):line(m)
        print('period',start,'to',start+6,'wall_ns',time.perf_counter_ns()-t,'cpu_ns',time.process_time_ns()-cpu)
    # One asymmetric mutation: forcing the right arm to be the left one changes A.
    v=param(3,1)
    z=three(v)
    w=three((v[0],v[1],v[2],v[1],v[0]))
    assert w[0]!=z[0]
    print('asymmetric m=34',z,'forced left square',w,'rejected')
    # The deliberately weakened tail certificate has to fail at the boundary.
    v=param(3,0)
    assert 8*(1<<3)<121 and gap(three(v))>0
    print('p=3 bound not conclusive, true gap positive')
