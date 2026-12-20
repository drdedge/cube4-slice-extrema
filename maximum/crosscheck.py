if not __debug__: raise RuntimeError("Assertions required")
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
def cones(V):
 signs=[]
 for s in S:
  h=[dot(v,s) for v in V]
  if min(h)<0<max(h):
   i=h.index(min(h));j=h.index(max(h))
   w=tuple(h[j]*a-h[i]*b for a,b in zip(V[i],V[j]));g=m.gcd(*w);w=tuple(x//g for x in w)
   for k in (i,j):yield from cones(V[:k]+[w]+V[k+1:])
   return
  if max(h)>0:signs.append(s)
 if len(signs)==5 and all(s.count(-1)<=1 for s in signs):return
 yield V,signs
D=list(C(range(5),4));I={x:i for i,x in enumerate(D)}
def trans(i,j):
 for x in D:
  n=x.count(i);y=list(x)
  r=[]
  for k in range(n+1):
   r.append((I[tuple(sorted(y))],m.comb(n,k)<<(4-n)))
   if k<n:y[y.index(i)]=j
  yield r
T={(i,j):list(trans(i,j)) for i,j in it.permutations(range(5),2)}
def split(p,i,j):return [sum(p[a]*b for a,b in row) for row in T[i,j]]
def net(p):return [p.get(k,0)*m.prod(m.factorial(k.count(i)) for i in set(k)) for k in D]
stats=collections.Counter()
def check(V,P,Q,H,depth=0):
 stats['all']+=1;stats['depth']=max(stats['depth'],depth)
 if min(H)>0 or max(H)<0 or min(P)>=0:return
 lo=hi=None
 for a,b in zip(P,Q):
  if b==0:
   if a<0:break
  elif b>0:
   if not hi or a*hi[1]<hi[0]*b:hi=a,b
  elif not lo or -a*lo[1]>-lo[0]*b:lo=-a,-b
  if lo and hi and lo[0]*hi[1]>hi[0]*lo[1]:break
 else:
  x,y=lo or hi or (0,1)
  assert y>0 and all(y*a-x*b>=0 for a,b in zip(P,Q))
  return
 if depth>=65 or stats['all']>250000:raise Exception(depth,[[round(a/v[0],6) for a in v] for v in V])
 i,j=max(E,key=lambda e:sum((a-b)**2 for a,b in zip(V[e[0]],V[e[1]])))
 W=[tuple(2*a for a in v) for v in V];w=tuple(a+b for a,b in zip(V[i],V[j]))
 for a,b in ((i,j),(j,i)):
  check(W[:a]+[w]+W[a+1:],split(P,a,b),split(Q,a,b),split(H,a,b),depth+1)
def run(V,signs):
 L=m.lcm(*(v[0] for v in V));V=[tuple(x*(L//v[0]) for x in v) for v in V]
 a,b,c,d,t=map(lin,zip(*V))
 N={}
 for s in signs:
  f=lin([dot(v,s) for v in V]);N=diff(N,mul(f,mul(f,f)),1,-m.prod(s))
 H=mul(t,t)
 H={k:10000*v for k,v in H.items()}
 for f in [a,b,c,d]:H=diff(H,mul(f,f),1,729)
 P=diff(mul(mul(a,b),mul(c,d)),mul(t,N),48*27*120778,100*100000)
 check(V,net(P),net(mul(H,mul(c,d))),net(mul(H,mul(a,a))))
V=[tuple(int(j<=i) for j in range(4))+(0,) for i in range(4)]+[(0,0,0,0,1)]
for l,(v,s) in enumerate(cones(V)):
 if not s:continue
 assert all(x[0]>0 for x in v)
 stats['cones']+=1
 run(v,s)
assert stats == dict(all=61823,cones=2535,depth=28)
print('PASS',stats)
