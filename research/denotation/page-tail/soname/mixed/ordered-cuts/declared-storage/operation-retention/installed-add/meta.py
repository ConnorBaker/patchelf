import json,struct as st,hashlib
from pathlib import Path
d=Path(__file__).resolve().parent;rs=json.loads((d/'corpus.json').read_text())
def su(b):
 off=st.unpack_from('<Q',b,40)[0];ss,sn=st.unpack_from('<HH',b,58);xs=[st.unpack_from('<IIQQQQIIQQ',b,off+i*ss) for i in range(sn)]
 return {t:[[s[6],hashlib.sha256(b[s[4]:s[4]+s[5]]).hexdigest()] for s in xs if s[1]==t] for t in [2,5,11,0x6ffffff6]}
out={}
for i,r in enumerate(rs):
 orig=su(Path(r['path']).read_bytes());out[i]={}
 for n in ['old','up']:
  f=d/f'previous/{i}-{n}'; comp=su(f.read_bytes());out[i][n]=[k for k in orig if orig[k]!=comp[k]]
(d/'changed-tables.json').write_text(json.dumps(out))
print(out[2],out[6])
