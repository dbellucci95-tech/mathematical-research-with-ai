"""Dense integer outer-product verification. Supply original certificate.json."""
from pathlib import Path
import json,sys
D=10**38
base=json.loads(Path(sys.argv[1]).read_text())
new=json.loads(Path('ceiling.json').read_text())
assert base['C']==79*20395**2*D+10**41
assert new['C']==31665897*10**47
I=range(64)
for X in [base['B'],base['G'],new['F']]:
 assert len(X)==64 and all(len(r)==64 and all(type(x)==int for x in r) for r in X)
def product_by_column(F):
 G=[[0 for j in I] for i in I]
 for k in I:
  for i in I:
   for j in I:G[i][j]+=F[i][k]*F[j][k]
 return G
g,h=map(product_by_column,(base['B'],new['F']))
a=max((abs(g[i][j]-base['G'][i][j]+int(i==j)*base['C']),i,j) for i in I for j in I)
b=max((abs(h[i][j]+g[i][j]-int(i==j)*new['C']),i,j) for i in I for j in I)
c=max((abs(h[i][j]+base['G'][i][j]-int(i==j)*(base['C']+new['C'])),i,j) for i in I for j in I)
assert a[0]<=D and b[0]<=D and c[0]<=a[0]+b[0]<=2*D
print('Maximum absolute residuals and locations')
for k,v in zip(('old','second','combined'),(a,b,c)):print(k,*v)
S=177949235**2*D-(base['C']+new['C']+64*3*D)
print('Upper rounding margin in units of 10^-52',S)
assert S>0
