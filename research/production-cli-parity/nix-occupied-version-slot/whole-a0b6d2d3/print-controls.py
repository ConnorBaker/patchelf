import ast,gzip,hashlib,json,os,stat,struct,subprocess
from pathlib import Path
from functools import cache
W=Path(__file__).parent.resolve();D=W/'print-controls';D.mkdir(exist_ok=True);srcs=W.parent/'case61';old=Path.home()/'.cache/patchelf-research/verified-native/b60ff3ebdd3d80d8e51993c16beba5cc8d3725a2c6def2bf021ac02e46c424cb/patchelf';new=W/'frozen';cpp=W/'suite/reference';script=W/'augmented/lean/tests/cases/61-cli-program-roles.sh';src=script.read_text().split("python3 - <<'PY'\n",1)[1].rsplit('\nPY',1)[0];probe=next(ast.literal_eval(r.value) for r in ast.parse(src).body if isinstance(r,ast.Assign) and any(isinstance(t,ast.Name)and t.id=='probe'for t in r.targets));sent=b'output sentinel\n'
def H(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def proc(cmd):
 r=subprocess.run(cmd,capture_output=True);return dict(rc=r.returncode,stdout=r.stdout.decode(),stderr=r.stderr.decode())
def view(p):
 b=p.read_bytes();o=struct.unpack_from('<Q',b,32)[0];size,n=struct.unpack_from('<HH',b,54);ph=[struct.unpack_from('<IIQQQQQQ',b,o+j*size)for j in range(n)];return dict(table=[o,ph],opaque=[(x,b[x[2]:x[2]+x[5]].hex())for x in ph if x[0]==0x6fffffb0])
def guest(p):return proc(['python3','-c',probe,str(p)])
def strip(p):
 s=p.with_name(p.name+'-stripped');assert not proc(['strip','--strip-debug','-o',s,p])['rc'];return s
rows=[];diff=[];source={}
for kind in ['baseline','opaque']:
 original=(srcs/(kind+'.so')).read_bytes();ph=struct.unpack_from('<Q',original,32)[0];e,n=struct.unpack_from('<HH',original,54);row=next(ph+i*e for i in range(n)if struct.unpack_from('<I',original,ph+i*e)[0]==2);start=struct.unpack_from('<Q',original,row+8)[0];width=struct.unpack_from('<Q',original,row+32)[0];stop=next(j+16 for j in range(0,width,16)if struct.unpack_from('<Q',original,start+j)[0]==0)
 for tail in [None,-1,0,1,15,16]:
  label='whole' if tail is None else str(tail);d=bytearray(original)
  if tail is not None:struct.pack_into('<QQ',d,row+32,stop+tail,stop+tail)
  p=D/(kind+'-'+label+'.so');p.write_bytes(d);initial=H(p);baseView=view(p);srcstrip=strip(p);sv=view(srcstrip);source[kind+'-'+label]=dict(sha=initial,fileSize=width if tail is None else stop+tail,throughNull=stop,view=baseView,stripped=sv,guest=guest(p),stripGuest=guest(srcstrip))
  for mode in ('default','forced') if tail is None else ('default',):
   before=['--force-rpath']if mode=='forced'else[]
   produce={}
   for writer,exe in [('d9',old),('current',new),('upstream',cpp)]:
    for tag,flags in [('print',['--print-rpath']),('set',['--set-rpath','/x']),('print-set',['--print-rpath','--set-rpath','/x']),('set-print',['--set-rpath','/x','--print-rpath'])]:
     out=D/'result.so';out.write_bytes(sent);out.chmod(0o640);args=[*before,*flags,*(['--output',out] if tag!='print' else []),p];r=proc([exe,*args]);item=dict(kind=kind,tail=label,mode=mode,writer=writer,operation=tag,inputSHA=initial,call=r,inputUnchanged=H(p)==initial,destMode=stat.S_IMODE(out.stat().st_mode),sentinel=out.read_bytes()==sent)
     if tag!='print' and not r['rc']:
      actual=view(out);item.update(sha=H(out),live=guest(out),opaqueExact=actual['opaque']==baseView['opaque'],phtExact=actual['table']==baseView['table']);produce[(writer,tag)]=item['sha']
      if tail is None:
       q=strip(out);item.update(strippedGuest=guest(q),stripOpaqueExact=view(q)['opaque']==sv['opaque'])
     if writer=='current':
      if tail==-1:
       if not(r['rc']==1 and not r['stdout'] and 'unterminated' in r['stderr'] and item['sentinel'] and item['destMode']==0o640):diff.append([kind,label,mode,tag,'truncated stop',r])
      else:
       expected='' if tag=='set' else '/old\n'
       if r['rc']!=0 or r['stdout']!=expected:diff.append([kind,label,mode,tag,'print/action',r])
       if tag!='print' and not r['rc']:
        live=[47,[[15 if mode=='forced' else 29,'/x']]]
        if json.loads(item['live']['stdout'])!=live or not item['opaqueExact'] or item['sha']!=produce.get(('d9','set')):diff.append([kind,label,mode,tag,'postcondition'])
        if tail is None and (json.loads(item['strippedGuest']['stdout'])!=live or not item['stripOpaqueExact']):diff.append([kind,label,mode,tag,'strip'])
     rows.append(item)
(D/'results.json').write_text(json.dumps({'candidate':H(new),'previous':H(old),'reference':H(cpp),'inputs':source,'results':rows,'unexpected':diff},indent=2));print('calls',len(rows),'unexpected',diff)
