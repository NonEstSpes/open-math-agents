from functools import cache
from math import prod,isqrt
from collections import Counter
from pathlib import Path
import json
@cache
def factor(n):
 if n>1000000:
  from subprocess import check_output
  return int(check_output(["factor",str(n)]).split()[1])
 for d in range(2,isqrt(n)+1):
  if n%d==0:return d
 return n
@cache
def threes(n):
 return 0 if n%3 else 1+threes(n//3)
def raw(N,O,k):
 z=[1]
 for q in O:z += [b*q for b in z if b*q<=N]
 for b in z:
  for j in range(k+1):
   x=2*b*3**j
   while x<N+1:x*=2
   yield x-1
stats=Counter(); top=0
def visit(X,N):
 global top
 top=max(top,N);stats['nodes']+=1
 O=tuple(q for q in X if all((p+1)%q for p in X))
 k=4-sum(threes(q+1) for q in X)
 cap=k+sum(p%3==2 or (p%3==1 and p%8==3) for p in O)
 if cap<3:stats['cap']+=1;return 'c'
 P=prod(X);S=prod(p+1 for p in X)
 if 128*S>=243*P:stats['over']+=1;return 'o'
 extra=sum(p%3==2 for p in O) if cap==3 else 0
 src=sum(p%24==19 for p in O) if cap==3 else 0
 rem=len(O)+k-extra-src
 if 128*(2**64+1)*S*(N+1)**(rem+1+extra)<243*2**64*P*(N-1)**rem*(N-3)*N**extra:
  stats['under']+=1;return 'u'
 # Finite classification over [N,2N-1)
 upper=2*N-1
 vals=sorted(set(p for p in raw(N,O,k) if N<=p<upper and p not in (23,137,547)))
 cuts=[]
 for q in vals:
  d=factor(q)
  if q==d:upper=q;break
  cuts.append(d)
 if upper>N:
  stats['jump']+=1;return ['j',upper,sorted(set(cuts)),visit(X,upper)]
 stats['split']+=1
 return ['s',visit((N,*X),N+1),visit(X,N+1)]
if __name__=='__main__':
 tree=visit((),5); print(stats,'max threshold',top)
 Path('certificate.json').write_text(json.dumps(tree,separators=(',',':')))
