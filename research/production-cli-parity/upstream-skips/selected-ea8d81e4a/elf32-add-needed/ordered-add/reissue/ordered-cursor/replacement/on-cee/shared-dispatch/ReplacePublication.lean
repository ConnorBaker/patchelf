import SlotSupport
import DependencySchedule
import DependentFile
open Patchelf Elf CLI ClassView OrderedAdd I386Image StoredNeeded ClassView.NeededRoleRows
open DirectRemoval (options writeOutput)
namespace CursorProvider
structure Published (src out old name : ByteArray) (q : Span) : Prop where
  meanings : Nonempty (EffectAt src out old name q)
  file : ∀ dest dbg path io next, IO.FS.readBinFile path io=.ok src next →
    flagFile (bare old name dest) (options dest dbg) path io=writeOutput ⟨dest⟩ out next

def fromOriginal (src old name : ByteArray) (q : Span) : Except String {out // Published src out old name q} := do
  let ⟨elf32,im,chosen⟩ ← needProof ((src[4]? == some 1)=true ∧ linuxMips32 src=false ∧ dependencyCursor src=some q) "original package cursor"
  let e := DependencyEdit.request [] [] [(old,name)]
  let ⟨(v,d,ws),planned⟩ ← record (DependencySchedule.gather src q e)
  let ⟨lic⟩ ← needProof (Licensed src ws (v.compactionReads d)) "dependency row writes conflict"
  let ⟨fields,equal⟩ ← narrowed src ws
  let r ← assess src old name q fields
  let ⟨changed⟩ ← needProof ((r.before == r.before.map e.apply)=false) "identity already realizes the request"
  have actual : dependencySlots src q e=.ok (emit src fields) := by
    rw [DependencySchedule.gathered,planned]
    exact equal.symm ▸ DynamicRows.write_useful lic
  return ⟨emit src fields,⟨⟨r⟩,by
    intro dest dbg path io next read
    obtain ⟨_,a,b⟩ := r.cache
    exact DependencyPublication.reached (.replace old name) src _ q dest dbg path io next read elf32 im chosen a b
      (DependencyPublication.changed _ _ _ _ r.source changed) actual (r.normal dest)⟩⟩
end CursorProvider
#print axioms CursorProvider.fromOriginal
