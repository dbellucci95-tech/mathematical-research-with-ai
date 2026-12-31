from pathlib import Path
import json
base=Path(__file__).resolve().parents[1]
src=base/'Proofs'/'Evidence'
rows=json.loads((base/'data/minors.json').read_text())
assert len(rows)==28
alln=[]
for batch in range(4):
    a=['import Evidence.Spec','namespace Sample','set_option maxRecDepth 8192','set_option maxHeartbeats 12000000']
    for j in range(batch*7,batch*7+7):
        row=rows[j]
        b=row['B']
        c=row['C']
        d=len(c)
        assert row['plus']==j%7
        assert d==([1,4,9,12,9,4,1] if batch%2==0 else [1,6,15,20,15,6,1])[j%7]
        a += [f'-- {row["design"]}, {row["menu"]}, initial + count {row["plus"]}',f'def columns{j} : Rows := '+str([list(z) for z in zip(*b)]),f'def left{j} : Rows := '+str(c),f'theorem minor{j} : valid {d} left{j} columns{j} = true := by decide +kernel']
    file=f'Evidence.Batch{batch}'
    (src/f'Batch{batch}.lean').write_text('\n'.join(a+['end Sample','']))
    alln.append('import '+file)
(src.parent/'Evidence.lean').write_text('\n'.join(alln)+'\n')
