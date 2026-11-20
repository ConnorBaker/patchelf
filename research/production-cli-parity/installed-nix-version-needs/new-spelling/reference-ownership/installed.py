from pathlib import Path
import ast,hashlib,json,os,re,subprocess,sys,struct
import argparse
cli=argparse.ArgumentParser(description="Measure original-role and observed package reference use.")
for key in ["work","scanner","nix","lib","seccomp","editor","native-client-code"]:
 cli.add_argument("--"+key,type=Path,required=True)
a=cli.parse_args();w=a.work.resolve();w.mkdir(parents=True)

orig={'cli':{'path':str(a.nix),'provider':str(a.lib)},'lib':{'path':str(a.lib),'provider':str(a.seccomp)}}
code=ast.parse(a.native_client_code.read_text())
exec(compile(ast.Module(body=[s for s in code.body if isinstance(s,ast.FunctionDef) and s.name in ['read','host','sha']],type_ignores=[]),'native-caller','exec'))
scanner=a.scanner.resolve()
def readroles(buf,hashbytes):
 u=lambda fmt,pos:struct.unpack_from('<'+fmt,buf,pos)
 ph=[u('II6Q',u('Q',32)[0]+56*i) for i in range(u('H',56)[0])]
 sh=[u('II4QII2Q',u('Q',40)[0]+64*i) for i in range(u('H',60)[0])]
 def mapva(addr):
  m=[p[2]+addr-p[3] for p in ph if p[0]==1 and p[3]<=addr<p[3]+p[5]]
  assert len(set(m))==1; return m[0]
 dyn,=[s for s in sh if s[1]==6];pool=sh[dyn[6]];base=pool[4]
 dynp,=[p for p in ph if p[0]==2];assert dynp[2]==dyn[4]
 refs=[];rows={}
 for at in range(dynp[2],dynp[2]+dynp[5],16):
  tag,val=u('QQ',at)
  if tag==0:break
  rows[tag]=val
  if tag in [1,14,15,29,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff]:refs.append(('dynamic.'+str(tag),val))
 assert mapva(rows[5])==base and rows[10]==pool[5]
 # Both named and loaded symbol table addresses are elected on these installed files.
 sy,=[s for s in sh if s[1]==11 and s[6]==dyn[6]];assert mapva(rows[6])==sy[4] and sy[9]==rows[11]
 hits=[m.start() for m in re.finditer(hashbytes,buf)]
 objs=[]
 for i in range(sy[5]//sy[9]):
  name,info,other,idx,val,size=u('IBBHQQ',sy[4]+i*sy[9]);refs.append((f'symbol.{i}',name))
  if idx and info%16==1 and size:
   for p in ph:
    if p[0]==1 and p[3]<=val<p[3]+p[5]:
     lo=p[2]+val-p[3]
     if any(lo<h+len(hashbytes) and h<lo+size for h in hits):objs.append(i)
 for sec in sh:
  if sec[1] not in [0x6ffffffd,0x6ffffffe] or sec[6]!=dyn[6]:continue
  tag=0x6ffffffc if sec[1]==0x6ffffffd else 0x6ffffffe
  assert mapva(rows[tag])==sec[4]
  at=sec[4]
  for i in range(sec[7]):
   if sec[1]==0x6ffffffe:
    _,cnt,file,aux,nxt=u('HHIII',at);refs.append((f'need.{i}',file));pos=at+aux
    for j in range(cnt):
     _,_,_,name,n=u('IHHII',pos);refs.append((f'needaux.{i}.{j}',name));pos+=n
   else:
    _,_,_,cnt,_,aux,nxt=u('HHHHIII',at);pos=at+aux
    for j in range(cnt):
     name,n=u('II',pos);refs.append((f'defaux.{i}.{j}',name));pos+=n
   at+=nxt
 path=next(o for k,o in refs if k=='dynamic.29');oldEnd=buf.index(0,base+path)+1
 hitrows=[];occ=[]
 for name,idx in refs:
  lo=base+idx;hi=buf.index(0,lo)+1
  if lo<oldEnd and base+path<hi:occ.append(name)
  if any(lo<h+len(hashbytes) and h<hi for h in hits):hitrows.append(name)
 return dict(hashOffsets=hits,coveredBy=hitrows,oldRunpathSpan=[base+path,oldEnd],pathReaders=occ,candidateObjects=objs,registeredStrings=len(refs),pool=[base,pool[5]])
def hist(file,key):
 b=file.read_bytes();return {'sha':sha(file),'stat':readroles(b,key.encode()[:32]),'scanner':subprocess.check_output([scanner,file,key],text=True).splitlines()}
r={}
for target,so in orig.items():
 src=Path(so['path']);prov=Path(so['provider']);ref=prov.parent.parent.name;needle=ref[:32].encode();edited=w/(target+'-normal');old=read(src)['path'];request=':'.join('$ORIGIN/providers' if x==str(prov.parent) else x for x in old.split(':'))
 assert request!=old and request.encode() not in src.read_bytes()
 subprocess.run([a.editor,'--set-rpath',request,'--output',edited,src],check=True)
 loc=edited.read_bytes().find(needle);buf=bytearray(edited.read_bytes());assert buf.count(needle)==1 and loc>=0;buf[loc]=ord('X')
 d=w/target;d.mkdir();(d/'providers').mkdir();alias=d/'providers'/prov.name;alias.symlink_to(prov);home=d/'home';home.mkdir()
 out=d/src.name;out.write_bytes(buf);out.chmod(0o755)
 def cli(expected):return host(out if target=='cli' else Path(orig['cli']['path']),out if target=='lib' else None,prov,home,expected)
 good=cli(alias);alias.unlink();removed=cli(alias)
 r[target]={'source':hist(src,ref),'normal':hist(edited,ref),'altered':hist(out,ref),'oneByte':loc,'input_provider':ref,'client':good,'without_alias':removed,'pathEqual':read(edited)==read(out)}
 print(target,r[target]['source']['stat'],r[target]['normal']['stat'],good['exit'],good['via_origin'],removed['exit'],removed['loaded'],flush=True)
(w/'installed.json').write_text(json.dumps(r,indent=2))
