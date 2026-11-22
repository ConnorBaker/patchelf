import sys,os,struct,subprocess,json,hashlib,binascii
from pathlib import Path
d,s=map(Path,sys.argv[1:]);env=dict(os.environ,LEAN_PATH=str(d/'trial/lib'));root=d/'debug';root.mkdir(exist_ok=True); original=Path(json.loads((d/'cases.json').read_bytes())['36'])
def run(args):return subprocess.run(args,env=env,capture_output=True,text=True)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def emit(src,out):
 out.write_bytes(b'sentinel');q=run([s/'lean','--run',d/'Public.lean','--force-rpath','--set-rpath','$ORIGIN/../lib','--output',out,src]);return {'exit':q.returncode,'error':q.stderr,'sha':sha(out),'sentinel':out.read_bytes()==b'sentinel'}
debug=root/'ffi.private.debug';input=root/'libffi.so';output=root/'patched.so'
subprocess.run(['objcopy','--only-keep-debug',original,debug],check=True)
subprocess.run(['objcopy','--strip-debug',f'--add-gnu-debuglink={debug}',original,input],check=True)
def section(path):
 b=path.read_bytes();off=struct.unpack_from('<Q',b,40)[0];n=struct.unpack_from('<H',b,60)[0];ix=struct.unpack_from('<H',b,62)[0];rows=[struct.unpack_from('<IIQQQQIIQQ',b,off+64*i) for i in range(n)]
 table=rows[ix];names=b[table[4]:table[4]+table[5]]
 for t in rows:
  if names[t[0]:].split(b'\0',1)[0]==b'.gnu_debuglink':return t[4],b[t[4]:t[4]+t[5]]
 raise ValueError('.gnu_debuglink')
def debugger(path):
 q=run(['gdb','-nx','-nh','-batch','-iex','set debuginfod enabled off','-ex',f'file {path}','-ex','info sources'])
 return dict(rc=q.returncode,sourceMention=('prep_cif.c' in q.stdout or 'src/aarch64/ffi.c' in q.stdout),crcWarning='CRC mismatch' in q.stderr,hasDebugFile='ffi.private.debug' in q.stdout)
record={'original':sha(input),'published':emit(input,output),'debugSHA':sha(debug),'debugCRC':binascii.crc32(debug.read_bytes())}
if not record['published']['exit']:
 offset,payload=section(output);record['debuglinkRetained']=section(input)[1]==payload;record['debuggerSource']=debugger(input);record['debuggerOutput']=debugger(output)
 bad=root/'wrong-crc.so';data=bytearray(output.read_bytes());data[offset+len(payload)-1]^=1;bad.write_bytes(data);record['debuggerWrongCRC']=debugger(bad)
 check=run([s/'lean','--run',d/'Negative.lean',input,bad,'$ORIGIN/../lib']);record['moverWrongCRC']=(check.stdout+check.stderr).strip();record['badCRCsha']=sha(bad)
b=bytearray(original.read_bytes());off=struct.unpack_from('<Q',b,40)[0];n=struct.unpack_from('<H',b,60)[0]
t=next(q for i in range(n) if (q:=struct.unpack_from('<IIQQQQIIQQ',b,off+i*64))[1]==6)
i=next(j for j in range(t[4],t[4]+t[5],16) if struct.unpack_from('<Q',b,j)[0] in [30,24]);struct.pack_into('<QQ',b,i,0x6ffffdfd,0)
pos=root/'position.so';pos.write_bytes(b);record['positional']=emit(pos,root/'position.out')
check=run([s/'lean','--run',d/'Negative.lean',pos,d/'36.public','$ORIGIN/../lib']);record['positionalMove']=(check.stdout+check.stderr).strip()
(d/'debug.json').write_text(json.dumps(record,indent=2));print(record)
