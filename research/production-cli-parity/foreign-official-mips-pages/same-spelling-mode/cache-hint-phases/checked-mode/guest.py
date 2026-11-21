import os,pathlib as pl,subprocess,sys,gzip,json,re
d,t,r=map(pl.Path,sys.argv[1:]);base='research/production-cli-parity/foreign-official-mips-pages/version-filename-origin'
for name in ['libs','override']:
 (t/name).mkdir(exist_ok=True)
 for lib in ['libfoo','libbar']:(t/name/(lib+'.so')).write_bytes(gzip.decompress(subprocess.check_output(['git','-C',r,'show',f'471decca:{base}/{lib}.gz'])))
res=[]
for tag,cached,empty in [(15,'reverse.new.result','edited-gnu'),(29,'convert.new.result','no-note.old.result')]:
 for env in [False,True]:
  values=[]
  for name in [cached,empty]:
   app=t/'program';app.write_bytes((d/name).read_bytes());app.chmod(0o755)
   p=subprocess.run([t/'guest/qemu-mipsel-static','-L',t/'guest','-E','LD_DEBUG=libs',*(['-E','LD_LIBRARY_PATH='+str(t/'override')] if env else []),app],capture_output=True,env={'LC_ALL':'C'})
   found=re.findall(r'calling init: (\$ROOT/(?:libs|override)/lib(?:foo|bar)\.so)',p.stderr.decode().replace(str(t),'$ROOT'))
   values.append([p.returncode,found]);assert p.returncode==(46 if env or tag==15 else 127)
  assert values[0]==values[1];res.append([tag,env,values])
print(json.dumps(res,indent=2))
