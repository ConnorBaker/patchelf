from pathlib import Path
import os,sys,subprocess as sp
w=Path(sys.argv[1]).resolve();sdk=Path(sys.argv[2]).resolve();repo=Path(sys.argv[3]).resolve()
bodies=(w/'ElectionBodies.lean').read_text()
laws=(w/'ElectionLaws.lean').read_text()
n='Patchelf.Elf.ClassView'
for tag in ['original','candidate']:
 b=w/tag/'comparison';b.mkdir(exist_ok=True);env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=str(b)+':'+str(w/tag/'lib'))
 (b/'ElectionBodies.lean').write_text(bodies);(b/'ElectionLaws.lean').write_text(laws)
 actual='original' if tag=='original' else 'candidate';lean='''import ElectionLaws
open Patchelf.Elf
namespace Patchelf.Elf.ClassView.WorldComparison
'''
 names=[('objects','mipsPathObjects','(s : ByteArray)','s'),('versions','mipsPathVersions','(s : ByteArray)','s'),('roles','View.mipsRoles','(v : View) (s : ByteArray) (linked : Bool)','v s linked'),('notes','visitNoteRoles','(s : ByteArray) (use : ProgramTableUse) (visit : Format → Span → List RuntimeNoteArea → Except String α)','s use visit'),('interp','interpreterWorldValues','(v : View) (s : ByteArray) (read : List LoadPages → Nat → Except String α)','v s read')]
 for short,orig,args,app in names:
  raw=('prior' if tag=='original' else 'next')+short+' phtWorlds '+app
  lean+=f'theorem {actual}_{short} {args} : {orig} {app} = {raw} := rfl\n'
  if tag=='candidate':
   lean+=f'theorem preserved_{short} {args} : {orig} {app} = prior{short} phtWorlds {app} :=\n  {short}_worlds phtWorlds {app}\n'
 if tag=='candidate':
  text=sp.check_output(['git','-C',repo,'show','1f7b21e59:lean/Patchelf/Elf/MipsRuntime.lean']).decode();u=text[text.index('def retainMipsRoles '):text.index('/-- Preserve the ordinary layout')].replace('def retainMipsRoles ','def priorRetain ',1).replace('(← view src).mipsRoles src','priorroles phtWorlds (← view src) src').replace('(← view dst).mipsRoles dst','priorroles phtWorlds (← view dst) dst');lean+=u+'''theorem preserved_retain (s t : ByteArray) (action : Option (Array (Nat × ByteArray) → Array (Nat × ByteArray))) :
    retainMipsRoles s t action = priorRetain s t action := by
  simp only [retainMipsRoles,priorRetain,preserved_roles] <;> rfl
'''
 lean+='end Patchelf.Elf.ClassView.WorldComparison\n'
 if tag=='candidate':lean+='\n'.join('#print axioms '+n+'.WorldComparison.preserved_'+k for k in [t[0] for t in names]+['retain'])+'\n'
 (b/'Bound.lean').write_text(lean)
 with (b/'proof.log').open('w') as log:
  for module in ['ElectionBodies','ElectionLaws','Bound']:
   sp.run([sdk/'lean','-DwarningAsError=true','-o',module+'.olean',module+'.lean'],env=env,cwd=b,stdout=log,stderr=sp.STDOUT,check=True)
  sp.run([sdk/'leanchecker','Bound'],env=env,cwd=b,stdout=log,stderr=sp.STDOUT,check=True)
 print(tag,'Bound kernel PASS',flush=True)
