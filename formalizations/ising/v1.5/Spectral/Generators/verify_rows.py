"""Cross-check all revised vectors shared with the rank witnesses. Run with path to the Ising project as sole argument."""
from pathlib import Path
import re,json,hashlib,sys
rows=json.loads(Path('rows.json').read_text())
d={(w,t):r for w,t,n,r in rows}
assert len(rows)==len(d)==553
source=Path(sys.argv[1],'Extension','VIVectorsR.lean').read_text()
orig=re.findall('def vR([ABC]+)_([0-6]) : Row := ⟨([^⟩]*)⟩',source)
assert len(orig)==76
for w,t,r in orig:
 assert d[(w,int(t))]==[int(x) for x in r.split(',')]
print('All',len(orig),'overlaps matched')
print('SHA256 rows.json',hashlib.sha256(Path('rows.json').read_bytes()).hexdigest())
print('Min/max vector entries', min(min(r) for r in d.values()), max(max(r) for r in d.values()))
