import itertools as it,math as m,collections
C=it.combinations_with_replacement
E=list(it.combinations(range(5),2))
S=list(it.product([1,-1],repeat=4))
def mul(x,y):
 r={}
 for a,b in x.items():
  for c,d in y.items():
   k=tuple(sorted(a+c));r[k]=r.get(k,0)+b*d
 return r
def lin(a):return {(i,):v for i,v in enumerate(a)}
def diff(x,y,k=1,l=1):return {i:k*x.get(i,0)-l*y.get(i,0) for i in x.keys()|y.keys()}
def dot(v,s):return sum(a*b for a,b in zip(v,s))-v[4]
walls={}
def cones(V):
 signs=[]
 def score(s):
  hs=[dot(v,s) for v in V]
  return sum(x>0 for x in hs)*sum(x<0 for x in hs)
 for s in sorted(S,key=score):
  h=[dot(v,s) for v in V]
  if min(h)<0<max(h):
   i=h.index(min(h));j=h.index(max(h))
   walls[tuple(V)]=(i,j,h[j],-h[i])
   w=tuple(h[j]*a-h[i]*b for a,b in zip(V[i],V[j]));g=m.gcd(*w);w=tuple(x//g for x in w)
   for k in (i,j):yield from cones(V[:k]+[w]+V[k+1:])
   return
  if max(h)>0:signs.append(s)
 yield V,signs

import json,sys
from pathlib import Path
if not __debug__: raise RuntimeError('Assertions required')
def row(xs):
 return '(row '+' '.join(str(x) if x>=0 else f'({x})' for x in xs)+')'
def points(V):return '['+','.join(map(row,V))+']'
def matrix(q):return '(row '+' '.join(row(q[i:i+5]) for i in range(0,25,5))+')'
def norm(v):return tuple(a//m.gcd(*v) for a in v)

V=[tuple(int(j<=i) for j in range(4))+(0,) for i in range(4)]+[(0,0,0,0,1)]
roots=list(cones(V))

def forms(v,signs):
 a,b,c,d,t=map(lin,zip(*v))
 N={}
 for s in signs:
  f=lin([dot(u,s) for u in v]);N=diff(N,mul(f,mul(f,f)),1,-m.prod(s))
 cd=mul(c,d)
 P=diff(mul(t,N),mul(mul(a,b),cd),100000000,48*41421357)
 H=[]
 for p in (1715728752,1715728754):
  h=diff(mul(t,t),{},10000000000)
  for f in [a,b,c,d]:h=diff(h,mul(f,f),1,p)
  H.append(h)
 return P,H,cd
