"""Put independently observed markers in the same nominal gap and at true EOF."""
import hashlib,json,os,struct,subprocess,sys
from pathlib import Path
d,editor,scanner,out=(Path(x).resolve() for x in sys.argv[1:]);out.mkdir()
for n in ['providers','old','alternate']:(out/n).symlink_to(d/n)
src=(d/'store.so').read_bytes()
refs=['sdfjjsa4m5m5pddbg7qqd7zymszfpnm3-libseccomp-2.6.1-lib','aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-hole','bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb-tail']
hole=b'USER-HOLE/'+refs[1].encode()+b'/END';tail=b'USER-TRAILER/'+refs[2].encode()+b'/EOF';at=0x26000
marked=bytearray(src);assert marked[at:at+len(hole)]==bytes(len(hole));marked[at:at+len(hole)]=hole;marked.extend(tail)
source=out/'source.so';source.write_bytes(marked)
def cmd(args,env=None):
 p=subprocess.run(args,capture_output=True,text=True,env=env);return [p.returncode,p.stdout.strip(),p.stderr]
def read(p):
 f=p.read_bytes()
 with p.open('rb') as stream:
  stream.seek(at);first=stream.read(len(hole));stream.seek(-len(tail),os.SEEK_END);last=stream.read()
 return {'sha':hashlib.sha256(f).hexdigest(),'size':len(f),'holeMatchesAtOriginal':first==hole,'tailMatchesAtEOF':last==tail,'markerCopies':[f.count(m) for m in [hole,tail]],'membership':cmd([scanner,p,*refs]),'raw':[f.count(n[:32].encode()) for n in refs],'guest':cmd([sys.executable,'-c','import ctypes,sys;d=ctypes.CDLL(sys.argv[1]);print(d.answer(),d.second_need())',p],env={**os.environ,'LD_LIBRARY_PATH':str(out/'alternate')})}
rows={'original':read(source)}
for name,flags in [('run',[]),('force',['--force-rpath']),('abi',['--force-rpath','--set-os-abi','Linux']),('print',['--force-rpath','--print-needed'])]:
 p=out/(name+'.so');q=cmd([editor,*flags,'--set-rpath','$ORIGIN/providers','--output',p,source]);rows[name]={'command':q,'read':read(p) if not q[0] else None}
 if not q[0]:
  repeat=out/(name+'-repeat.so');rep=cmd([editor,*flags,'--set-rpath','$ORIGIN/providers','--output',repeat,p]);rows[name]['repeat']=[rep,repeat.read_bytes()==p.read_bytes() if not rep[0] else False]
(out/'report.json').write_text(json.dumps(rows,indent=2));print(rows)
