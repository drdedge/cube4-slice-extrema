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
 if len(signs)==5 and (-1,1,1,1) in signs:return
 yield V,signs

import json,sys
from pathlib import Path
if not __debug__: raise RuntimeError('Assertions required')
def row(xs):
 return '(row '+' '.join(str(x) if x>=0 else f'({x})' for x in xs)+')'
def points(V):return '['+','.join(map(row,V))+']'
def matrix(q):return '(row '+' '.join(row(q[i:i+5]) for i in range(0,25,5))+')'
def norm(v):return tuple(a//m.gcd(*v) for a in v)
def descend(V,s,node):
 if len(node)==4:
  i,j,left,right=node
  assert 0<=i<j<5
  w=norm(tuple(a*V[j][0]+b*V[i][0] for a,b in zip(V[i],V[j])))
  yield from descend(V[:i]+[w]+V[i+1:],s,left)
  yield from descend(V[:j]+[w]+V[j+1:],s,right)
  return
 assert len(node)==26 and all(type(x)==int for x in node)
 k,*q=node
 assert k>=0
 a,b,c,d,t=map(lin,zip(*V))
 h=diff(mul(t,t),{},10000)
 for f in [a,b,c,d]:h=diff(h,mul(f,f),1,729)
 N={}
 for sign in s:
  f=lin([dot(v,sign) for v in V])
  N=diff(N,mul(f,mul(f,f)),1,-m.prod(sign))
 P=diff(mul(mul(a,b),mul(c,d)),mul(t,N),48*27*120778,10000000)
 Q={}
 for coeff,(f,g) in zip(q,it.product([a,b,c,d,t],repeat=2)):
  Q=diff(Q,mul(f,g),1,-coeff)
 z=diff(P,mul(h,Q),k,-1)
 assert all(z.get(j,0)>=(0 if k else 1) for j in C(range(5),4))
 yield (V,k,q)
V=[tuple(int(j<=i) for j in range(4))+(0,) for i in range(4)]+[(0,0,0,0,1)]
trees=json.loads(Path(__file__).with_name('cover.json').read_text())
roots=[(v,s) for v,s in cones(V) if s]
assert len(roots)==len(trees)==16
header='import Integer\nnamespace Cube4Maximum.Subdivision\nset_option maxHeartbeats 4000000\n'
chunks=[]
for n,((v,s),tree) in enumerate(zip(roots,trees)):
 for rays,k,q in descend(v,s,tree):
  index=len(chunks)
  args=points(rays)+' '+points([u+(0,) for u in s])+' '+str(k)+' '+matrix(q)
  chunks.append(f'theorem terminal{index:03} : tests {args} = true := by decide +kernel\n')
assert len(chunks)==406
print('PASS 16 initial cones, 406 terminal certificates')
if len(sys.argv)>1:
 dest=Path(sys.argv[1])
 dest.mkdir(exist_ok=True)
 sys.path.insert(0,str(Path(__file__).resolve().parent))
 from assemble import assemble
 assemble(dest,roots,trees,walls,V,points,row)
 for start in range(0,len(chunks),10):
  text=header+''.join(chunks[start:start+10])+'end Cube4Maximum.Subdivision\n'
  (dest/f'Batch{start//10:02}.lean').write_bytes(text.encode())
