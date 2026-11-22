"""Pinned upstream's name-elected paths versus numeric-link and runtime readings."""
import argparse, hashlib, json, os, pathlib, runpy, shutil, struct, subprocess, sys, tempfile
sys.dont_write_bytecode=True
HERE=pathlib.Path(__file__).resolve().parent
ROOT=next(p for p in HERE.parents if p.name=='research')
FIX=ROOT/'production-cli-parity/dual-path-provider/package-contract/all-runpaths/independent-readers'
WIRE=FIX.parent/'stored-index/wire-validity/fixtures.py'
def sha(b): return hashlib.sha256(b).hexdigest()
def observe(b):
 ph=struct.unpack_from('<Q',b,32)[0];psz,pn=struct.unpack_from('<HH',b,54)
 ps=[struct.unpack_from('<IIQQQQQQ',b,ph+i*psz) for i in range(pn)]
 sh=struct.unpack_from('<Q',b,40)[0];ss,sn,ni=struct.unpack_from('<HHH',b,58)
 hs=[struct.unpack_from('<IIQQQQIIQQ',b,sh+i*ss) for i in range(sn)]
 def string(pool,i):
  if i>=len(pool): return {'error':'index outside pool','index':i,'size':len(pool)}
  end=pool.find(b'\0',i)
  return {'error':'missing NUL'} if end<0 else {'hex':pool[i:end].hex(),'text':pool[i:end].decode(errors='replace')}
 def region(h):return b[h[4]:h[4]+h[5]]
 def fileoff(v,n):
  owners=[p for p in ps if p[0]==1 and p[3]<=v and v+n<=p[3]+p[5]]
  assert len(owners)==1
  p=owners[0];return p[2]+v-p[3]
 def mapped(v,n):
  off=fileoff(v,n);return b[off:off+n]
 def rows(blob):
  out=[]
  for i in range(0,len(blob)-15,16):
   t,v=struct.unpack_from('<QQ',blob,i)
   if not t:break
   out.append((t,v))
  return out
 def details(rs,pool,poolfile,dynamicfile):
  result=[]
  for ordinal,(t,v) in enumerate(rs):
   if t not in (1,15,29):continue
   end=pool.find(b'\0',v) if v<len(pool) else -1
   result.append({'tag':t,'index':v,'row_ordinal':ordinal,'row_file_offset':dynamicfile+16*ordinal,'row_hex':b[dynamicfile+16*ordinal:dynamicfile+16*(ordinal+1)].hex(),'pool_file_offset':poolfile,'pool_size':len(pool),'string_file_offset':poolfile+v,'nul_file_offset':poolfile+end if end>=0 else None,'ntbs_within_declared_pool':end>=v and end<len(pool),'decoded':string(pool,v)})
  return result
 names=region(hs[ni]);named=[i for i,h in enumerate(hs) if string(names,h[0]).get('text')=='.dynstr']
 linked=[]
 for i,h in enumerate(hs):
  if h[1]==6:
   rs=rows(region(h));pool=region(hs[h[6]])
   linked.append({'section':i,'section_header_file_offset':sh+i*ss,'dynamic_file_offset':h[4],'dynamic_size':h[5],'link':h[6],'pool_section_name':string(names,hs[h[6]][0]),'pool_section_type':hs[h[6]][1],'pool_section_flags':hs[h[6]][2],'pool_section_va':hs[h[6]][3],'pool_file_offset':hs[h[6]][4],'pool_hex':pool.hex(),'role_reads':details(rs,pool,hs[h[6]][4],h[4]),'pool_size':len(pool),'needed':[[v,string(pool,v)] for t,v in rs if t==1],'paths':[[t,v,string(pool,v)] for t,v in rs if t in (15,29)],'named_paths':[[t,v,string(region(hs[named[0]]),v)] for t,v in rs if t in (15,29)] if len(named)==1 else None})
 runtime=[]
 for p in ps:
  if p[0]==2:
   rs=rows(mapped(p[3],p[5]));st=[v for t,v in rs if t==5];sz=[v for t,v in rs if t==10];assert len(st)==len(sz)==1
   pool=mapped(st[0],sz[0]);runtime.append({'va':p[3],'dynamic_file_offset':fileoff(p[3],p[5]),'dynamic_size':p[5],'pool_file_offset':fileoff(st[0],sz[0]),'pool_hex':pool.hex(),'role_reads':details(rs,pool,fileoff(st[0],sz[0]),fileoff(p[3],p[5])),'pool_va':st[0],'pool_size':sz[0],'needed':[[v,string(pool,v)] for t,v in rs if t==1],'paths':[[t,v,string(pool,v)] for t,v in rs if t in (15,29)]})
 return {'linked':linked,'runtime':runtime,'named_pool_sections':named,'named_pools':[{'section':i,'type':hs[i][1],'flags':hs[i][2],'va':hs[i][3],'file_offset':hs[i][4],'size':hs[i][5],'hex':region(hs[i]).hex()} for i in named]}
def execute(editor,inspect=None):
 assert os.uname().machine=='aarch64'
 assert sha((FIX/'fixture.py').read_bytes())=='a6bf785349df6bcf5b0137c24e18b986162f83f01664e4de6dae3305bdaed524'
 assert sha(WIRE.read_bytes())=='7b7ba0e2dfc8e76e479e55e7333267dd9a47357feedcd1f1ed7ce62d58394d93'
 assert sha(editor.read_bytes())=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
 env={k:v for k,v in os.environ.items() if not k.startswith('LD_') and k!='PATCHELF_DEBUG'}
 def run(a,cwd,extra=None):
  q=subprocess.run([str(x) for x in a],cwd=cwd,env=env|(extra or {}),capture_output=True)
  return {'argv':[str(x) for x in a],'status':q.returncode,'stdout':q.stdout.decode(errors='replace'),'stderr':q.stderr.decode(errors='replace')}
 with tempfile.TemporaryDirectory(prefix='upstream-dual-pool-') as tmp:
  w=pathlib.Path(tmp);gen=runpy.run_path(str(FIX/'fixture.py'));gen['generate'](w)
  subprocess.run([sys.executable,'-B',WIRE,FIX,w],check=True,capture_output=True)
  b=(w/'control').read_bytes();hs=gen['sections'](b);_,dh,dy=hs['.dynamic'];sy=hs['.dynsym'][2]
  pos=next(i for i in range(dy[4],dy[4]+dy[5],16) if struct.unpack_from('<Q',b,i)[0]==29)
  for n in [29,30]:
   data=bytearray((w/str(n)).read_bytes());struct.pack_into('<I',data,dh+40,sy[6]);(w/f'same{n}').write_bytes(data)
   data[pos:dy[4]+dy[5]]=data[pos+16:dy[4]+dy[5]]+bytes(16);(w/f'new{n}').write_bytes(data)
  for folder in ['RIGIN','value']:
   (w/folder).mkdir();shutil.copyfile(w/'libpkgdep.so',w/folder/'libpkgdep.so')
  records={}
  for name,raw in [('new29','RIGIN'),('new30','RIGIN'),('same29','RIGIN'),('same30','RIGIN'),('29','value')]:
   src=w/name;before=src.read_bytes();dest=w/(name+'.edited');dest.write_bytes(b'UNCHANGED SENTINEL');dest.chmod(0o640)
   sourceprint=run([editor,'--print-rpath',src],w)
   printout=run([editor,'--print-rpath','--output',dest,src],w);printed=dest.read_bytes();dest.write_bytes(b'UNCHANGED SENTINEL')
   sourceguest=run([sys.executable,'-c','import ctypes,sys;ctypes.CDLL(sys.argv[1],mode=ctypes.RTLD_GLOBAL);print(ctypes.CDLL(sys.argv[2]).value())',w/'libpkgdep.so',src],w)
   assert sourceguest['status']==0 and sourceguest['stdout']=='37\n',sourceguest
   edit=run([editor,'--set-rpath',raw,'--output',dest,src],w);out=dest.read_bytes()
   r={'request':raw,'source_sha256':sha(before),'source':observe(before),'print_source':sourceprint,'print_with_output':printout,'print_destination_unchanged':printed==b'UNCHANGED SENTINEL','print_destination_equals_source':printed==before,'print_destination_sha256':sha(printed),'source_glibc_preload':sourceguest,'source_glibc_library_path':run([sys.executable,'-c','import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).value())',src],w,{'LD_LIBRARY_PATH':str(w)}),'edit':edit,'source_unchanged':src.read_bytes()==before,'destination_sha256':sha(out),'sentinel_unchanged':out==b'UNCHANGED SENTINEL'}
   if edit['status']==0:
    r['output']=observe(out);r['print_output']=run([editor,'--print-rpath',dest],w)
    r['glibc']=run([sys.executable,'-c','import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).value())',dest],w)
    r['glibc_preload']=run([sys.executable,'-c','import ctypes,sys;ctypes.CDLL(sys.argv[1],mode=ctypes.RTLD_GLOBAL);print(ctypes.CDLL(sys.argv[2]).value())',w/'libpkgdep.so',dest],w)
    r['glibc_library_path']=run([sys.executable,'-c','import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).value())',dest],w,{'LD_LIBRARY_PATH':str(w)})
    r['readelf']=run(['readelf','-lW','-SW','-dW',dest],w)
   else: assert r['sentinel_unchanged']
   assert r['source_unchanged'];records[name]=r
  for name,r in records.items():
   assert r['edit']['status']==0 and r['print_destination_equals_source']
   assert r['output']['runtime'][0]['paths'][0][2]['text']==r['request']
   assert r['glibc_preload']['status']!=0 and 'QQQQ' in r['glibc_preload']['stderr']
   expected='IGIN' if name in ('new30','same30') else 'RIGIN'
   assert r['output']['linked'][0]['paths'][0][2]['text']==expected
  if inspect is not None: inspect(w)
  text=json.dumps(records,indent=2).replace(str(w),'$WORK')
  return json.loads(text)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('upstream',type=pathlib.Path);p.add_argument('--output',type=pathlib.Path);a=p.parse_args();r=execute(a.upstream.resolve());text=json.dumps(r,indent=2)+'\n'
 if a.output:a.output.write_text(text)
 else:print(text,end='')
