from pathlib import Path
import sys
m,out=map(Path,sys.argv[1:])
def section(file,a,b):
 t=(m/(file+'.lean')).read_text(); return t[t.index(a):t.index(b,t.index(a))]
def headed(file):
 return section(file,'namespace Patchelf.Research.Growth\n','end Patchelf.Research.Growth').split('\n',1)[1]
oldReady=section('Applicable','def ready (','end Patchelf.Research.Growth').replace('observe (mipsPathSource v src false)','observe (Legacy.scrub v src)').replace('same ▸ clean','same ▸ Legacy.scrubSame clean')
oldRights=headed('AdmitScrub').replace('scrubRelocations v src rows ready','scrubRelocations v src rows (Legacy.samePlan ready)').replace('attached (preflight v src)','attached (Legacy.preflight v src)')
oldRoles=section('PublicRole','private instance','/-- Qualification')
oldRel=headed('OriginalRel')
s='import HistoryNames\nopen Patchelf Elf ClassView Fields Fields.Columns\nopen Patchelf.Research.MipsGrowth DirectRelocations\nnamespace Patchelf.Research.Growth.Previous\n'+oldReady+'\n'+oldRights+'\n'+oldRel+'\n'+oldRoles+'''
def file (src raw : ByteArray) (page : Nat) (force : Bool) : Except String ByteArray := do
  let x ← ready src raw page force
  let _ ← originalRoles x
  let o := x.val
  let _ ← Objects.original src o.o.v o.choice.plan (o.o.move o.b raw) _ o.choice.profile o.roles.geometry
  let _ ← commonVersions o
  let _ ← originalRel src o.b raw o.o o.refs page o.choice o.original o.scrub o.roles
  o.choice.plan.emit
end Patchelf.Research.Growth.Previous
'''
out.write_text(s)
