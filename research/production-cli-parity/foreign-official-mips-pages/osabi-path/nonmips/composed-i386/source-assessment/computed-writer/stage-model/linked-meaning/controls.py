from pathlib import Path
import struct,subprocess,sys,os,tempfile
repo,sdk=map(Path,sys.argv[1:3]); prefix=sys.argv[3];src=subprocess.check_output(['git','-C',repo,'show','2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386'])
u=lambda b,i: struct.unpack_from('<I',b,i)[0]
def word(b,i,v): c=bytearray(b);struct.pack_into('<I',c,i,v);return bytes(c)
sh=u(src,32); place=next(sh+40*i for i in range(struct.unpack_from('<H',src,48)[0]) if u(src,sh+40*i+4)==6);dyn=u(src,place+16);needed=next(dyn+8*i for i in range(u(src,place+20)//8) if u(src,dyn+8*i)==1)
pool=sh+40*u(src,place+24); size=u(src,pool+20);base=u(src,pool+16);old=u(src,needed+4)
inputs={'original':src,'index-zero':word(src,needed+4,0),'suffix':word(src,needed+4,old+1),'last':word(src,needed+4,size-1),'past-end':word(src,needed+4,size),'wrong-link':word(src,place+24,0),'no-last-nul':src[:base+size-1]+b'x'+src[base+size:]}
if '--staged' in sys.argv[4:]:inputs={'linux-staged':src[:7]+bytes([3])+src[8:]}
with tempfile.TemporaryDirectory() as l:
 d=Path(l)
 for n,b in inputs.items():(d/n).write_bytes(b)
 r=subprocess.run([sdk/'bin/lean','--run',Path(__file__).resolve().with_name('Controls.lean'),*inputs],env=dict(os.environ,LEAN_PATH=prefix),cwd=d,text=True,capture_output=True,check=True)
 lines=[]
 for part in r.stdout.splitlines():
  if part.startswith(' '):lines[-1]+=' '+part.strip()
  else:lines.append(part)
 for line in lines:
  print(line)
  name=line.split()[0]; expected=name in ['original','linux-staged','index-zero','suffix','last'] and ' [] ' not in line.split('Except.')[0]
  assert 'Except.ok' in line if expected else 'Except.error' in line,line
 assert len(lines)==10*len(inputs)
