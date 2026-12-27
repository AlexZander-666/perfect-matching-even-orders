"""Two exact procedures for the same parametrized tree, standard library only."""
from functools import lru_cache
from math import comb
import time

X=(0,1,0)
ONE=(1,0,0)
def add(*items):
    return tuple(map(sum, zip(*items)))
def mul(*items):
    a,b,c=ONE
    for u,v,w in items:
        a,b,c=a*u,a*v+b*u,a*w+b*v+c*u
    return a,b,c
@lru_cache(None)
def P(n):
    return tuple((comb(n,i) << (n-i)) if n>=i else 0 for i in range(3))
@lru_cache(None)
def Q(n):
    return (1,n,n*(n-1)//2)
@lru_cache(None)
def arm(a,b):
    w=add(mul(Q(1),P(a)),Q(a))
    z=mul(P(b),add(Q(a+1),mul(X,P(a+1))))
    return add(mul(Q(b),w),z),z
def central(v,empty=X):
    a,b,c,d,e=v
    assert min(v)>=0
    l,lf=arm(a,b)
    r,rf=arm(e,d)
    return mul(Q(c),l,r),mul(P(c),lf,rf),mul(empty,P(c),l,r)
def three(v):
    return add(*central(v))
def gap(t):
    a,b,c=t
    return a*c-b*b

def tree(v):
    # path numbers 0..8, then 9=U_C. The arms are attached to 0,3,9,5,8.
    assert len(v)==5 and min(v)>=0
    edges=[(i,i+1) for i in range(8)]+[(4,9)]
    matching=[(0,1),(2,3),(4,9),(5,6),(7,8)]
    k=10
    for i,n in zip((0,3,9,5,8),v):
        for _ in range(n):
            edges.extend(((i,k),(k,k+1)))
            matching.append((k,k+1))
            k+=2
    assert k==2*(5+sum(v)) and sorted(x for pair in matching for x in pair)==list(range(k))
    assert set(matching)<=set(edges) and len(set(edges))==k-1==len(edges)
    return k,edges

def polyplus(u,v):
    w=list(u)+[0]*max(0,len(v)-len(u))
    for i,n in enumerate(v): w[i]+=n
    return w
def times(u,v):
    w=[0]*(len(u)+len(v)-1)
    for i,x in enumerate(u):
        for j,y in enumerate(v): w[i+j]+=x*y
    return w
def rooted(graph,root=0):
    # Raw independence polynomials in the size variable, no matching supplied.
    n,edges=graph
    adj=[[] for _ in range(n)]
    for i,j in edges:
        assert i!=j
        adj[i].append(j)
        adj[j].append(i)
    order=[root]
    par={root:None}
    for i in order:
        for j in adj[i]:
            if j==par[i]: continue
            assert j not in par
            par[j]=i
            order.append(j)
    assert len(order)==n
    states={}
    for i in reversed(order):
        no,yes=[1],[0,1]
        for j in adj[i]:
            if j!=par[i]:
                a,b=states.pop(j)
                no,yes=times(no,polyplus(a,b)),times(yes,a)
        states[i]=no,yes
    seq=polyplus(*states[root])
    assert len(seq)==n//2+1 and seq[0]==1 and seq[1]==n
    return tuple((seq[::-1]+[0,0])[:3])
def check(v):
    val=three(v)
    independent=rooted(tree(v))
    assert val==independent,(v,val,independent)
    return val
def controls():
    v=(9,3,4,3,9)
    ref=(272465,20730788,1623529558)
    parts=central(v)
    assert check(v)==ref and gap(ref)==12589409919526
    assert parts[-1]==(0,4343056,219553568)
    print('m=33, U,V,empty',parts,'total',ref,'gap',gap(ref))
    wrong=add(*central(v,ONE))
    assert wrong!=ref and wrong[0]==ref[0]+4343056
    print('wrong central empty=1:',wrong,'rejected at defect 0')
    edge=rooted((2,[(0,1)]))
    bad=add(ONE,ONE,ONE)
    assert edge==add(ONE,ONE,X)==(2,1,0) and bad!=edge
    print('edge true',edge,'mutated',bad,'rejected')
    v=(0,)*5
    print('zero attachments',v,check(v))
if __name__=='__main__':
    controls()
