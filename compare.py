"""Compare Fan's five-pair weight bound with the elementary uniform estimate."""
from itertools import product
from first_check import param
from count41 import rooted,tree,three,gap

def optimum(weights):
    # State 0 = empty, 1 = U, 2 = V. A forbidden arrow has ends 1 and 2.
    rows=[]
    for s in product(range(3),repeat=5):
        if any(s[i]==1 and s[j]==2 for i,j in [(0,1),(1,2),(3,2),(4,3)]):
            continue
        rows.append((s.count(0),sum(w for w,t,b in zip(weights,s,(2,1,1,1,2)) if t==b)))
    assert len(rows)==153
    return tuple(min(c for k,c in rows if k<=r) for r in range(3))

if __name__=='__main__':
    assert optimum((2,1,1,1,2))==(3,2,0)
    for m in range(33,222):
        p,j=divmod(m-12,7)
        v=param(p,j)
        assert optimum(v)==(3*p+1,2*p,0)
        z=three(v)
        assert z==rooted(tree(v)) and gap(z)>0
        if p>=4:
            y=2**p
            assert gap(z)>=(8*y-121)*(2**(v[0]+v[-1])*y)**2
    assert 4096*214**2>=2**27 and 4096*221**2==200052736<2**28
    assert 228**2<2*221**2
    print("PASS fixed projection, exact weights and two counts for 33 through 221; sufficient bound at 29")
