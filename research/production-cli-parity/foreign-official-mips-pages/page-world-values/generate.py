from pathlib import Path
import re, subprocess,sys,os,tempfile
w=Path(sys.argv[1]).resolve()
repo=Path(sys.argv[2]).resolve()
rev='1f7b21e5994aea633994f1fecd1ccd383f44e38b'
g=lambda *a,env=None:subprocess.check_output(['git','-C',str(repo),*a],env=env)
src={};candidate={}
files=['ClassCacheNotes','MipsRuntime','ClassPathSlot']
with tempfile.TemporaryDirectory(dir=w) as tmp:
 env=dict(os.environ,GIT_INDEX_FILE=str(Path(tmp)/'index'));g('read-tree',rev,env=env);g('apply','--cached',str(w/'proposal.patch'),env=env)
 for f in files:
  p='lean/Patchelf/Elf/'+f+'.lean';src[f]=g('show',rev+':'+p).decode();candidate[f]=g('show',':'+p,env=env).decode()
sel=[('interpreterWorldValues',files[0],'def checkInterpreterNames','interp'),('visitNoteRoles',files[0],'def roleNotes','notes'),('View.mipsRoles',files[1],'def linuxMips32','roles'),('mipsPathObjects',files[2],'/-- Reopen','objects'),('mipsPathVersions',files[2],'def setClassPath','versions')]
get=lambda s,n,stop:s[s.index('def '+n+' '):s.index(stop,s.index('def '+n+' '))]
a='import Patchelf.Elf.ClassPathSlot\nnamespace Patchelf.Elf.ClassView.WorldComparison\n'
a+='abbrev Election := View → (Nat → Slot → Nat) → ProgramTableUse → Except String (List (Nat × List LoadPages × List Nat))\n'
e=' (elect : Election) '
a+=get(candidate[files[0]],'View.worldValues','/-- Read the glibc interpreter').replace('def View.worldValues ','def values'+e).replace('phtWorlds v','elect v')
for name,f,end,short in sel:
 for tag,records in [('prior',src),('next',candidate)]:
  block=get(records[f],name,end).replace('def '+name+' ','def '+tag+short+e,1).replace('phtWorlds v','elect v').replace('v.worldValues ','values elect v ')
  a+=block
a+='end Patchelf.Elf.ClassView.WorldComparison\n'
(w/'ElectionBodies.lean').write_text(a)
