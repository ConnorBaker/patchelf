from paired import *
sdk=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin/lean';p=d/'product/lean';env=os.environ|{'LEAN_PATH':str(p/'.lake/build/lib/lean')+':'+str(p/'.lake/packages/Cli/.lake/build/lib/lean')};out={}
for name in ('Patchelf.CLI','Patchelf.Main'):
 for decl,expected in [('Patchelf.Elf.Adapter.toElfFile',0),('Patchelf.Elf.DynamicSection.assembleEntries',1),('Patchelf.Elf.LayoutCtx',1)]:
  f=d/'API.lean';f.write_text('import '+name+'\n#check '+decl+'\n');q=sp.run([sdk,f],env=env,capture_output=True,text=True);out[name+' '+decl]=[q.returncode,(q.stdout+q.stderr).replace(str(d),'$STAGE')];assert q.returncode==expected,(name,decl,out)
put('exports.json',out)
