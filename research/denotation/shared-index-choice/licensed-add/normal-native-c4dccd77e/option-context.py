from paired import *
import runpy
q=runpy.run_path(str(r/'research/denotation/shared-index-choice/reached/replay.py'))
observe=runpy.run_path(str(r/'research/production-cli-parity/add-rpath-composition/role-transfer/replay.py'))['observe']
w=d/'option-context';w.mkdir()
srcs=list(q['sources'](w));v={}
base=['--add-rpath','x'];env={k:z for k,z in os.environ.items() if not k.startswith('LD_') and k!='PATCHELF_DEBUG'}
for kind,entry,hide,src in srcs:
 if entry or hide:continue
 v[kind]={'source':suite.digest(src),'initialGuest':q['guest'](src),'initialRoles':observe(src),'requests':{}}
 def snap(rc):return rc.decode('utf8',errors='backslashreplace').replace(str(w),'$WORK')
 for lab,args in [('bare',base),('debug',['--debug',*base]),('environment-debug',base),('no-sort',['--no-sort',*base]),('print-before',['--print-rpath',*base]),('print-after',[*base,'--print-rpath']),('print-only',['--print-rpath']),('page-size-4096',['--page-size','4096',*base]),('force',['--force-rpath',*base])]:
  row=v[kind]['requests'][lab]={'argv':[*args,'--output','$DEST','$ORIGINAL'],'envOverride':{'PATCHELF_DEBUG':'1'} if lab=='environment-debug' else {},'editors':{}}
  for name,f in [('a2d8',selected),('candidate',ed),('upstream',kit.REFERENCE)]:
   dst=w/('written-'+kind+'-'+lab+'-'+name);dst.write_bytes(b'sentinel');dst.chmod(0o640);st=dst.stat()
   c=sp.run([f,*args,'--output',dst,src],capture_output=True,env=env|row['envOverride']);data=dst.read_bytes()
   item={'status':c.returncode,'stdout':snap(c.stdout),'stderr':snap(c.stderr),'sha':h(data),'size':len(data),'originalUnchanged':suite.digest(src)==v[kind]['source']}
   if data==b'sentinel':item['preserved']=st.st_mtime_ns==dst.stat().st_mtime_ns and st.st_mode==dst.stat().st_mode
   else:
    item.update(guest=q['guest'](dst), roles=observe(dst), oldCellBytes=data[65256:65264].hex())
   row['editors'][name]=item
put('option-context.json.gz',v)
