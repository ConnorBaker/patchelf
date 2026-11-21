import struct,json,hashlib,sys
from pathlib import Path
def read(path):
 b=path.read_bytes();H=struct.unpack_from('<HHIIIIIHHHHHH',b,16);ph=H[4];sh=H[5];P=[struct.unpack_from('<8I',b,ph+i*H[8]) for i in range(H[9])];S=[struct.unpack_from('<10I',b,sh+i*H[10]) for i in range(H[11])]
 dyn=next(s for s in S if s[1]==6);pool=S[dyn[6]];rows=list(struct.iter_unpack('<II',b[dyn[4]:dyn[4]+dyn[5]]));stop=next(i for i,r in enumerate(rows) if r[0]==0);k=next(i for i,r in enumerate(rows) if r[0]==0x70000035)
 def name(ix):return b[pool[4]+ix:b.index(0,pool[4]+ix)].decode()
 refs=[(i,tag,ix,name(ix)) for i,(tag,ix) in enumerate(rows) if tag in (1,15,29)]
 return dict(size=len(b),sha=hashlib.sha256(b).hexdigest(),pht=ph,sht=sh,pool=[pool[3],pool[4],pool[5]],dyn=[dyn[3],dyn[4],dyn[5]],refs=refs,stop=stop,debug=[k,rows[k][1],(dyn[3]+k*8+rows[k][1])%2**32],loads=[(row[1],row[2],row[4],row[5],row[7]) for row in P if row[0]==1])
if __name__=='__main__':
 for f in sys.argv[1:]:print(f,json.dumps(read(Path(f))))
