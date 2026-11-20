import argparse,hashlib,json,os,re,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ['source','old','world','editor','out']:p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();a.out.mkdir();orig=a.source.read_bytes();H=hashlib.sha256
assert H(orig).hexdigest()=='0381b7429cb97428c64f8401a0757a10bee934d58574f7ccfe09cf57b8aaadb3'
sh=struct.unpack_from('<Q',orig,40)[0];header=sh+21*64;off,size=struct.unpack_from('<QQ',orig,header+24)
assert size==512 and struct.unpack_from('<QQQQ',orig,off+31*16)==(0,1540,0,37)
def run(args,**kw):
 z=subprocess.run(args,capture_output=True,text=True,timeout=40,**kw);return z.returncode,z.stdout.strip(),z.stderr.strip()
def observe(f):
 code,version,trace=run([f,'--version'],cwd=a.world,env={'PATH':os.defpath,'LC_ALL':'C','LD_DEBUG':'libs'})
 b=f.read_bytes(); dyn=[struct.unpack_from('<QQ',b,off+16*i) for i in range(37)]
 return dict(sha=H(b).hexdigest(),native=[code,version,re.findall(r'calling init: (.*libapt-private.so.0.0)\s*$',trace,re.M)],printed=run([a.editor,'--print-rpath',f]),strsz=next(val for tag,val in dyn if tag==10),shtSize=struct.unpack_from('<Q',b,header+32)[0],rows3132=dyn[31:33])
observed=dict(original=observe(a.source),old=observe(a.old))
for case,activate,grow in [('activate-only',True,False),('extent-only',False,True),('both',True,True)]:
 b=bytearray(orig)
 if activate:struct.pack_into('<Q',b,off+31*16,29)
 if grow:struct.pack_into('<Q',b,header+32,528)
 f=a.out/case;f.write_bytes(b);f.chmod(0o755);obs=observe(f);obs['changed']=[i for i,(x,y) in enumerate(zip(orig,b)) if x!=y]
 repeat=a.out/(case+'-repeat');repeat.write_bytes(b'sentinel')
 obs['repeatCommand']=run([a.editor,'--set-rpath','GLIBCXX_3.4.32','--output',repeat,f])
 if not obs['repeatCommand'][0]:repeat.chmod(0o755);obs['repeat']=observe(repeat)
 else:assert repeat.read_bytes()==b'sentinel'
 observed[case]=obs
assert observed['both']['native'][:2]==[0,'apt 9.7.6 (arm64)'] and len(observed['both']['changed'])==2
print(json.dumps(observed,indent=2))
