from pathlib import Path
import hashlib,struct,subprocess,os,json,shutil
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def invoke(args,**kwargs):
 p=subprocess.run(args,capture_output=True,**kwargs)
 return {'status':p.returncode,'stdout':p.stdout.decode(errors='replace').strip(),'stderr':p.stderr.decode(errors='replace').strip()}
def fixture(data,edits):
 b=bytearray(data)
 for off,fmt,vals in edits:struct.pack_into(fmt,b,off,*vals)
 return bytes(b)
def create(base):
 one=(base/'one').read_bytes()
 both=one.replace(b'$ORIGIN/a\0',b'$ORIGIN/b\0')
 edits=[(0x4064,'<I',(31,)),(0x4054,'<I',(8,)),(0x4044,'<I',(42,))]
 hold=fixture(both,edits)
 inputs={'both-b':both,'hold4':hold,'aliased':hold.replace(b'libchoice.so\0',b'liboption.so\0'),
 'changed-alt':both.replace(b'libchoice.so\0',b'liboption.so\0'),
 'mapped-audit':fixture(hold,[(0x6f54+17*8,'<II',(0x6ffffefc,8))]),
 'linked-audit':fixture(one,[(0x3f54+14*8,'<II',(0x6ffffefc,8))]),
 'linked-aux':fixture(one,[(0x3f54+14*8,'<II',(0x7ffffffd,8))])}
 for key,data in inputs.items():(base/key).write_bytes(data);(base/key).chmod(0o755)
 return inputs
def matrix(base,editor,qemu,loader):
 clean_env={k:v for k,v in os.environ.items() if not k.startswith('LD_') and not k.startswith('QEMU_')}
 data=create(base); results=[]
 specs=[('hold4','b','VER_2'),('aliased','b','VER_2'),('mapped-audit','b','VER_2'),
  ('linked-audit','a','VER_2'),('linked-aux','a','VER_2'),
  ('both-b','a','VER_2'),('changed-alt','a','VER_2'),('hold4','','VER_2'),
  ('hold4','/','VER_2'),('hold4','a','VER_2'),('linked-audit','a','foo.so'),('linked-aux','a','foo.so')]
 for i,(key,path,name) in enumerate(specs):
  src=base/key; dest=base/(key+'-'+str(i)+'.out'); dest.write_bytes(b'preserved sentinel\n');dest.chmod(0o755)
  old='liboption.so' if key in ['aliased','changed-alt'] else 'libchoice.so'
  text='$ORIGIN'+('/'+path if path not in ['','/'] else path)
  for sub in ['a','b','']:
   (base/sub).mkdir(exist_ok=True);shutil.copyfile(base/'old.so',base/sub/old);shutil.copyfile(base/'both.so',base/sub/name)
  argv=['--set-rpath',text,'--replace-needed',old,name,'--output',str(dest),str(src)]
  res=invoke([editor]+argv)
  rec={'source':key,'src':digest(src),'text':text,'old':old,'new':name,'destination':dest.name,'command':res,'sha':digest(dest)}
  for label,p in [('before',src),('after',dest)]:
   if label=='after' and res['status']:continue
   rec[label]=[invoke([qemu,loader,p],env=dict(clean_env,**env)) for env in [{},{'LD_BIND_NOW':'1'}]]
  if not res['status']:
   for sub in ['a','b','']:(base/sub/name).unlink()
   rec['withdrawn']=[invoke([qemu,loader,dest],env=dict(clean_env,**env)) for env in [{},{'LD_BIND_NOW':'1'}]]
  results.append(rec)
 return results
if __name__=='__main__':
 import argparse
 ap=argparse.ArgumentParser()
 for k in ['base','editor','qemu','loader','out']:ap.add_argument(k,type=Path)
 a=ap.parse_args();a.out.write_text(json.dumps(matrix(a.base.resolve(),a.editor.resolve(),a.qemu.resolve(),a.loader.resolve()),indent=2)+'\n')
