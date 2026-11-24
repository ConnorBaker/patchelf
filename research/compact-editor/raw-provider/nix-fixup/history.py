from pathlib import Path
import sys,subprocess
r,dest,selected=map(Path,sys.argv[1:])
base='17a7758c6246e5c957ad0e0f6ba84891bc253aef'
old=subprocess.check_output(['git','-C',r,'show',base+':editor/proofs/Slot.lean'],text=True)
# Authenticate the original helpers used by both source constructors.
# The two changed computational helpers are materialized and compared below.
current=selected.read_text()
for start,end in [('private def need','/-- Both source views'),('private theorem inside','private def qualifyNamed')]:
    assert old[old.index(start):old.index(end)] == current[current.index(start):current.index(end)]
head=old[:old.index('namespace Fit')].replace('import Named','import Slot\nimport Named',1).replace('deriving instance DecidableEq for Area, Entry\n','')
head+='open private need checked present role idx optionEq pathPair inside qualifyNamed from Slot\nnamespace Fit\n'
pair=old[old.index('private def pathPair'):old.index('private theorem inside')].replace('def pathPair','def oldPair',1)
named=old[old.index('private def qualifyNamed'):old.index('/-- Source admission')].replace('def qualifyNamed','def oldNamed',1).replace('← pathPair','← oldPair').replace('Named.fromRows (dyn','Named.fromRows (reversed := false) (dyn')
oldQ=old[old.index('def qualify ('):old.rindex('end Fit')].replace('def qualify (','def oldQualify (',1).replace('← pathPair','← oldPair').replace('← qualifyNamed','← oldNamed')
agreement='''
private theorem oldPair_eq (rs pre dep shape field empty) :
    pathPair false rs pre dep shape field empty = oldPair rs pre dep shape field empty := by
  unfold pathPair oldPair
  split
  next dep i eq => simp only [Bool.false_eq_true,ite_false] at eq; subst rs; rfl
  next eq => simp only [Bool.false_eq_true,ite_false] at eq; subst rs; rfl
  next notNonempty notEmpty =>
    split <;> simp_all

private theorem oldNamed_eq (src g pos pre old path post provider capacity fits requestClean room free) :
    qualifyNamed false src g pos pre old path post provider capacity fits requestClean room free =
      oldNamed src g pos pre old path post provider capacity fits requestClean room free := by
  simp only [qualifyNamed, oldNamed, oldPair_eq]
  rfl

private theorem pushMap (f : β → γ) (x : Except ε α) (k : α → Except ε β) :
    Except.map f (x >>= k) = (x >>= fun a => Except.map f (k a)) := by cases x <;> rfl

theorem sameQualify (src : ByteArray) (text : String) : qualify src text = oldQualify src text := by
  simp only [qualify,qualifiedAction,oldQualify,pushMap,oldPair_eq,oldNamed_eq]
  rfl
end Fit
#print axioms Fit.sameQualify
'''
pub=old[old.index('def Published ('):old.index('private def need')].replace('def Published (','def historicalPublished (',1)
pub+='example (src out : ByteArray) (text : String) : Published src out text = historicalPublished src out text := rfl\n'
dest.write_text(head+pub+pair+named+oldQ+agreement)
