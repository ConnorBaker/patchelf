from paired import *
import struct
w=d/'case61';w.mkdir()
script=sp.check_output(['git','-C',r,'show','7a53c74723f3b0125bf7fb044e95654a0b43e1d4:lean/tests/cases/61-cli-program-roles.sh'],text=True)
code=script.split("python3 - <<'PY'\n")[1].split('\nPY')[0]
mark='        for query,stdout in'
code=code[:code.index(mark)]+"        (STORE/('tail'+str(tail))).write_bytes(changed)\n    (STORE/'base').write_bytes(b)\n"
os.environ['PATCHELF_BIN']=str(selected)
ns={'STORE':w};exec(compile(code,'pinned-case61','exec'),ns)
def bounds(f):
 b=f.read_bytes();e=ns['Elf'](b);return [(i,p[0],p[2],p[5],p[2]+p[5]-len(b)) for i,p in enumerate(e.ph) if p[0]!=0 and p[5] and p[2]+p[5]>len(b)]
def live(f):
 p=sp.run([sys.executable,'-c',ns['probe'],f],capture_output=True,text=True);return [p.returncode,p.stdout.strip(),p.stderr]
z={}
for tail in [-1,0,1,15,16,'base']:
 src=w/('tail'+str(tail) if tail!='base' else 'base');rec={'sha':suite.digest(src),'size':src.stat().st_size,'overrun':bounds(src),'live':live(src),'outcomes':{}};z[tail]=rec
 for printFirst in [False,True]:
  for lab,ex in [('old',selected),('upstream',kit.REFERENCE),('new',ed)]:
   key=lab+str(int(printFirst));dst=w/(src.name+'-'+key);dst.write_bytes(b'sentinel');dst.chmod(0o640);st=dst.stat()
   prefix=['--print-rpath'] if printFirst else []
   q=sp.run([ex,*prefix,'--set-rpath','/x','--output',dst,src],capture_output=True,text=True)
   v={'rc':q.returncode,'stdout':q.stdout,'stderr':q.stderr,'sha':suite.digest(dst),'size':dst.stat().st_size}
   rec['outcomes'][key]=v
   if q.returncode:v['sentinel']=dst.read_bytes()==b'sentinel' and st.st_mode==dst.stat().st_mode and st.st_mtime_ns==dst.stat().st_mtime_ns
   else:v['overrun']=bounds(dst);v['live']=live(dst);vr=sp.run([ed,'validate',dst],capture_output=True,text=True);v['newValidate']=[vr.returncode,vr.stderr.strip()]
put('case61.json.gz',{str(k):v for k,v in z.items()})
for k,v in z.items():print(k,v['size'],v['overrun'],[(i,a['rc'],a.get('overrun'),a.get('stderr','')[:85])for i,a in v['outcomes'].items() if i.endswith('0')])
