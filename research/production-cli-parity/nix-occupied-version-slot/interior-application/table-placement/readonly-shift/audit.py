from pathlib import Path
import hashlib,json,os,struct,subprocess,sys
from construct import construct,headers
work,orig,up=map(Path,sys.argv[1:])
key=b'application-owned-bytes-read-by-the-running-ELF'
request='/lib/'+'z'*200
def invoke(argv,env=None):
 z=subprocess.run(argv,env=env,capture_output=True)
 return {'rc':z.returncode,'stdout':z.stdout.decode(errors='replace'),'stderr':z.stderr.decode(errors='replace')}
def read(f):
 raw=f.read_bytes();ph,sh,progs,secs=headers(raw)
 dy,=[r for r in progs if r[0]==2]
 at=dy[2]; cells={}
 while 1:
  k,val=struct.unpack_from('<QQ',raw,at);at+=16
  if k==0:break
  cells[k]=val
 pool=cells[5]; cap=cells[10]; pathTag=15 if 15 in cells else 29; pi=cells[pathTag]
 def locate(va,page):
  out=None
  for i,r in enumerate(progs):
   if r[0]!=1:continue
   start=r[3]//page*page; fstart=r[2]//page*page;end=(r[3]+r[5]+page-1)//page*page
   if start<=va<end:out=(i,r[1],fstart+va-start)
  return out
 pages={}
 for page in [4096,16384,65536]:
  samples={}
  for va in [pool,pool+cap-1,0x40,0x254,0x278,0xe1c,0x8000,0x10000,0x1fd18,0x1fd28,0x2000f]:
   pos=locate(va,page)
   samples[hex(va)]=None if pos is None else [*pos,raw[pos[2]]]
  origins=[locate(pool+i,page) for i in range(cap)]
  assert all(q and q[0]==origins[0][0] and q[1]==origins[0][1] and q[2]==origins[0][2]+j for j,q in enumerate(origins))
  strOff=origins[0][2];path=raw[strOff+pi:raw.index(0,strOff+pi)].decode()
  rr=[(r[3]//page*page,(r[3]+r[5]+page-1)//page*page,r[1]) for r in progs if r[0]==1]
  pages[str(page)]={'poolFirst':origins[0],'poolLast':origins[-1],'path':path,'roundedLoads':rr,'samples':samples}
 def srefs():
  tab=next(x for x in secs if x[1]==11);pool=secs[tab[6]]; names={}
  for i in range(tab[5]//24):
   idx=struct.unpack_from('<I',raw,tab[4]+i*24)[0];start=pool[4]+idx
   names[i]=raw[start:raw.index(0,start)].decode()
  return names
 def sect_symbols():
  symbols=[]
  for sym in [h for h in secs if h[1]==2]:
   for i in range(sym[5]//24):
    idx,info,other,sect,val,size=struct.unpack_from('<IBBHQQ',raw,sym[4]+i*24)
    if info&15==3 and sect<len(secs):symbols.append([sect,val-secs[sect][3]])
  return symbols
 return {'hash':hashlib.sha256(raw).hexdigest(),'length':len(raw),'programCount':len(progs),'filePHT':ph,'pathTag':pathTag,'pool':pool,'poolSize':cap,'oldSpellingOccurrences':raw.count(b'/old'),'programs':progs,'noteReaders':[(r[0],r[2],raw[r[2]:r[2]+r[5]].hex()) for r in progs if r[0] in [4,0x6474e553,0x600000fb]],'frame':hashlib.sha256(raw[0xe1c:0xfd18]).hexdigest(),'keyCopies':raw.count(key),'keyPosition':raw.find(key),'pages':pages,'dynNames':srefs(),'localSectionOwners':sect_symbols(),'execution':invoke([f,'3612',key.decode()],dict(os.environ,LD_PRELOAD=str(work/'loaded.so')+':'+str(work/'alias.so')))}
res={}
for name,src in [('original',orig),('whole',work/'alias-whole'),('suffix',work/'alias-suffix')]:
 base=read(src);res[name]={'source':base,'trials':{}}
 for mode,tag in [('run',29),('force',15)]:
  for editor in ['shift','upstream']:
   lab=f'{name}-{editor}-{mode}';f=work/lab
   if editor=='shift':f.write_bytes(construct(src,request.encode(),tag));f.chmod(0o755)
   else:subprocess.run([up,*(['--force-rpath'] if tag==15 else []),'--set-rpath',request,'--output',f,src],check=True)
   st=work/(lab+'-stripped');subprocess.run(['strip','--strip-debug','-o',st,f],check=True);st.chmod(0o755)
   z=read(f);sz=read(st);res[name]['trials'][editor+'-'+mode]={'published':z,'stripped':sz}
   if editor=='shift':
    assert z['programCount']==base['programCount'] and z['filePHT']==base['filePHT']
    assert z['keyPosition']==base['keyPosition'] and z['keyCopies']==1 and z['frame']==base['frame'] and z['noteReaders']==base['noteReaders']
    assert z['dynNames']==base['dynNames'] and z['localSectionOwners']==base['localSectionOwners']
    assert all(pg['path']==request and pg['poolFirst'][1]==5 for pg in z['pages'].values())
    assert z['execution']['rc']==0 and sz['execution']['rc']==3
    assert ('called path alias' in z['execution']['stderr'])==(name!='original')
 out=work/(name+'-source-stripped');subprocess.run(['strip','--strip-debug','-o',out,src],check=True);out.chmod(0o755)
 res[name]['strippedSource']=read(out)
(work/'result.json').write_text(json.dumps(res,indent=2)+'\n')
