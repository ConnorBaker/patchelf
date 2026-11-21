from pathlib import Path
import subprocess,hashlib,json,struct,os,re,tempfile,argparse,gzip
SRC=Path('/nix/store/ps20z0si9yp6zyk8101hp6mvhz2zfmip-nix-pgo-2.36.0pre20261113_602cd88/bin/nix');H=lambda b:hashlib.sha256(b).hexdigest();NATIVE='df2b697a96cc45859839ac0a356faf074debc77cfa5bce5f9c7170f3b544892e';CPP=Path.home()/'.cache/patchelf-research/retired-experiments/suite-native-parents-20261120/linked-inputs/direct/reference-patchelf'
def image(p):
 b=Path(p).read_bytes();assert b[4:6]==b'\x02\x01';ph,sh=struct.unpack_from('<QQ',b,32);ps,pn,ss,sn,ni=struct.unpack_from('<5H',b,54);P=[struct.unpack_from('<II6Q',b,ph+i*ps)for i in range(pn)];S=[struct.unpack_from('<II4QII2Q',b,sh+i*ss)for i in range(sn)]
 def rows(pos,n):
  out=[]
  for at in range(pos,pos+n,16):
   k,v=struct.unpack_from('<QQ',b,at)
   if k==0:return out
   out.append((k,v))
  raise ValueError('no terminator')
 def physical(va,n):
  xs={x[2]+va-x[3]for x in P if x[0]==1 and x[3]<=va and va+n<=x[3]+x[5]};assert len(xs)==1,xs;return xs.pop()
 def refs(rr,pos,n):
  pool=b[pos:pos+n];return[(k,pool[v:pool.index(0,v)].decode())for k,v in rr if k in[1,14,15,29,0x6ffffefc,0x6ffffefb,0x7ffffffd,0x7fffffff,0x6ffffefa]]
 d=next(s for s in S if s[1]==6);sp=S[d[6]];sr=rows(d[4],d[5]);dp=next(x for x in P if x[0]==2);mr=rows(dp[2],dp[5]);tags=dict(mr);po=physical(tags[5],tags[10]);ip=next(x for x in P if x[0]==3);interp=b[ip[2]:ip[2]+ip[5]].rstrip(b'\0').decode()
 return dict(sha256=H(b),bytes=len(b),abi=b[7],abiVersion=b[8],section=refs(sr,sp[4],sp[5]),mapped=refs(mr,po,tags[10]),sectionRows=sr,mappedRows=mr,coordinates=dict(pht=[ph,ps*pn],sht=[sh,ss*sn],linkedDynamic=[d[4],d[5]],mappedDynamic=[dp[2],dp[5]],dynamicVA=dp[3],linkedPool=[sp[4],sp[5]],mappedPool=[po,tags[10]],poolVA=tags[5]),interpreter=interp)
def run(cmd,fds=()):
 r=subprocess.run([str(x)for x in cmd],capture_output=True,text=True,timeout=30,pass_fds=fds);return dict(rc=r.returncode,stdout=r.stdout,stderr=r.stderr)
def listing(exe,loader):
 r=run([loader,'--list',exe]);providers=[];anon=[];other=[]
 for line in r['stdout'].splitlines():
  s=line.strip();m=re.fullmatch(r'(.*?)\s+=>\s+(.*?)\s+\(0x[0-9a-fA-F]+\)',s)
  if m:
   name,file=m.groups()
   if name or file:providers.append([name,file])
   else:anon.append(s)
   continue
  m=re.fullmatch(r'(.*?)\s*\(0x[0-9a-fA-F]+\)',s)
  if m:
   name=m.group(1).strip()
   if name:providers.append([name,name])
   else:anon.append(s)
  elif s:other.append(s)
 return dict(**r,lines=len(r['stdout'].splitlines()),providers=providers,anonymous=anon,other=other)
def experiment(W):
 orig=image(SRC);assert orig['sha256']=='099b6b11e5063e0dedf60106a73ce6267634182cbf6b41d888d660c07f4adb1d';old=next(v for k,v in orig['section']if k in[15,29]);request='$ORIGIN/libs:'+old;(W/'ff').write_bytes(b'\xff');missing=W/'missing';assert not missing.exists();fd=os.memfd_create('exact-native');subprocess.run(['zstd','-qdc',Path.home()/'.cache/patchelf-research/verified-native'/NATIVE/'patchelf.zst'],stdout=fd,check=True);assert H(os.pread(fd,os.fstat(fd).st_size,0))==NATIVE
 out=dict(source=orig,request=request,sourceVersion=run([SRC,'--version']),sourceList=listing(SRC,orig['interpreter']),native=NATIVE,cpp=H(CPP.read_bytes()),cases={})
 for label,editor,force in [('joint-ordinary',f'/proc/self/fd/{fd}',False),('joint-forced',f'/proc/self/fd/{fd}',True),('cpp-forced',CPP,True)]:
  folder=W/label;folder.mkdir(exist_ok=True);dest=folder/'nix';assert not dest.exists();argv=['--set-os-abi','@'+str(W/'ff'),'--set-os-abi','gnu','--allowed-rpath-prefixes','@'+str(missing)]+(['--force-rpath']if force else[])+['--set-rpath',request,'--output',dest,SRC];r=run([editor,*argv],(fd,));entry=dict(command=r,args=[str(x)for x in argv]);out['cases'][label]=entry
  if r['rc']==0:
   info=image(dest);entry.update(image=info,version=run([dest,'--version']),list=listing(dest,orig['interpreter']));tag=15 if force else 29
   for world in ['section','mapped']:
    a=orig[world];b=info[world];expected=[(tag,request)if k in[15,29]else(k,v)for k,v in a];entry[world+'Comparison']=dict(pointwise=b==expected,paths=[(k,v)for k,v in b if k in[15,29]],nonpathSame=[x for x in a if x[0]not in[15,29]]==[x for x in b if x[0]not in[15,29]],oldPathPositions=[i for i,x in enumerate(a)if x[0]in[15,29]],newPathPositions=[i for i,x in enumerate(b)if x[0]in[15,29]],expected=expected)
  assert r['rc']==0, r
  assert entry['version']==out['sourceVersion']
  assert entry['list']['providers']==out['sourceList']['providers']
  assert entry['list']['rc']==0 and not entry['list']['other']
  for world in ['section','mapped']:
   assert entry[world+'Comparison']['paths']==[(tag,request)]
   assert entry[world+'Comparison']['nonpathSame']
  print(label,r['rc'],entry['sectionComparison']['pointwise'],entry['list']['lines'],flush=True)
 assert H(SRC.read_bytes())==orig['sha256'];os.close(fd);return out

if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,required=True);args=ap.parse_args()
 assert not args.output.exists(), 'Use a fresh receipt path'
 with tempfile.TemporaryDirectory(prefix='nix-osabi-order-') as d:
  result=experiment(Path(d))
  result['sourceUnchanged']=H(SRC.read_bytes())==result['source']['sha256']
  result['replayNote']='Anonymous address line counts may vary; named pairs are compared in order.'
  args.output.write_bytes(gzip.compress((json.dumps(result,indent=2)+'\n').encode(),mtime=0))
