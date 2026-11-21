import sys,json,hashlib,subprocess,tempfile
from pathlib import Path
d=Path(sys.argv[1]);h=lambda b:hashlib.sha256(b).hexdigest()
archive=json.loads((d/'prior-long.json').read_bytes())
def edit(editor,source,args):
 with tempfile.TemporaryDirectory() as temp:
  out=Path(temp)/'emitted';out.write_bytes(b'sentinel');out.chmod(0o640)
  p=subprocess.run([d/editor,*args,'--output',out,source],capture_output=True);b=out.read_bytes()
  return dict(status=p.returncode,stdout=p.stdout.decode(errors='replace'),error=p.stderr.decode(errors='replace'),emitted=h(b),size=len(b),mode=oct(out.stat().st_mode&511),sentinel=b==b'sentinel')
res=[]
for src in sorted((d/'fixtures').iterdir()):
 name=src.name;req='/nonexistent:$ORIGIN/libs' if name.endswith('.elf') else '$ORIGIN/libss'
 for mode,opt in [('default',[]),('forced',['--force-rpath'])]:
  for action,args in [('long',opt+['--set-rpath',req]),('print+same',opt+['--print-rpath','--set-rpath','/nonexistent']),('ABI+same',opt+['--set-os-abi','FreeBSD','--set-rpath','/nonexistent']),('same+debug-tag',opt+['--set-rpath','/nonexistent','--add-debug-tag'])]:
   rows={tool:edit(tool,src,args) for tool in ['candidate','previous','reference']}
   if action=='long':assert rows['candidate']['emitted']==rows['previous']['emitted']==archive[name]['long'][mode]['sha'],(name,mode,rows)
   res.append(dict(input=h(src.read_bytes()),file=name,args=args,action=action,observed=rows))
for f in sorted((d/'abi').iterdir()):
 args=['--set-os-abi','FreeBSD'];rows={tool:edit(tool,f,args) for tool in ['candidate','previous','reference']}
 assert rows['candidate']==rows['previous']
 res.append(dict(file=f.name,input=h(f.read_bytes()),args=args,action='abi',observed=rows))
(d/'companions.json').write_text(json.dumps(res,indent=2)+'\n')
