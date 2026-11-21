from pathlib import Path
import sys,struct,json
w=Path(sys.argv[1]);r={}
def value(b):
 u=lambda p:struct.unpack_from('<I',b,p)[0];h=lambda p:struct.unpack_from('<H',b,p)[0]
 s=u(32);sz=h(46);n=h(48);names=u(s+h(50)*sz+16);i,=[s+j*sz for j in range(n) if b[names+u(s+j*sz):].split(b'\0',1)[0]==b'.comment']
 pos,ln=u(i+16),u(i+20);return dict(offset=pos,size=ln,bytes=b[pos:pos+ln].hex())
for case in ['free','neighbor','owned-size','owned-padding']:
 a=value((w/'input'/(case+'.so')).read_bytes());r[case]={'source':a}
 for ed in ['candidate','reference']:
  x=(w/(ed+'-'+case+'.out')).read_bytes()
  if x.startswith(b'\x7fELF'):r[case][ed]=value(x)
(w/'comment.json').write_text(json.dumps(r,indent=2)+'\n')
