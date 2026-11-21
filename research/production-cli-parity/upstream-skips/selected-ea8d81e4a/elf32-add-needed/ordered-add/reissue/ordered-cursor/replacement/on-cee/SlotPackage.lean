import SlotPublic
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
  let ⟨(ws,rights),planned⟩ ← record (schedule src q e)
  let ⟨lic⟩ ← needProof (Licensed src ws rights) "dependency row writes conflict"
  let ⟨fields,equal⟩ ← narrowed src ws
  let r ← assess src old name q fields
  let ⟨changed⟩ ← needProof ((r.before == r.before.map e.apply)=false) "identity already realizes the request"
  have actual : dependencySlots src q e=.ok (emit src fields) := by
    rw [schedule_eq,planned]
    exact equal.symm ▸ DynamicRows.write_useful lic
  return ⟨emit src fields,⟨⟨r⟩,by
    intro dest dbg path io next read
    obtain ⟨first,last⟩ := selects r dest changed
    exact reached src _ old name dest dbg path io next read elf32 im chosen first actual last⟩⟩
end CursorProvider
#print axioms CursorProvider.fromOriginal
