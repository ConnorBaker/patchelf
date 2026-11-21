import RoleDemand
import ProjectChangedFile
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement
open ClassView.NeededRoleRows VersionWord.Joint
namespace ReadProjection
def role (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (o : Nat)
    (valid : Licensed src ws []) : Except String {r // readRole v (emit src ws) ls o=.ok r} := do
  let m ← mapped v src ws ls o
  let ⟨_,names⟩ ← record (refStrings m.pool m.rows)
  let g ← MixedStorage.group v src ws ls valid m.rows m.pool
  let ⟨_,sym⟩ ← projectedSymbol src ws v ls m.root m.rows m.pool
  let ⟨d⟩ ← needProof ((m.rows.filter (·.1 == 0x6ffffffc)).isEmpty=true) "has VERDEF"
  return ⟨_,readRole_of_projected m names g.read sym d⟩

def elected (src : ByteArray) (ws : Words) (pairs : List Names) : Except String
    {s : Source × Source // elect src=.ok (some s.1) ∧ elect (emit src ws)=.ok (some s.2) ∧
      (rolesMeaning s.1.view.format s.1.roles pairs == rolesMeaning s.2.view.format s.2.roles [])=true} := do
  let o ← owner src
  let v := o.source.view
  let ls := o.source.layers
  let ⟨f,hf⟩ ← record (identify src)
  let ⟨shape⟩ ← needProof (f=v.format ∧ Licensed src ws (MappedElection.support src v)) "header changed"
  have same := MappedElection.selectors src ws v (shape.1 ▸ hf) o.header shape.2
  have pages := same.2.1.trans o.pages
  have origins := (same.2.2 ls).trans o.origins
  let ⟨objects,data⟩ ← projectObjects src ws o
  let ⟨names,linked⟩ ← MixedStorage.linkedRead v src ws stringRefTag
  have valid : Licensed src ws [] := ⟨shape.2.1,by simp⟩
  let ⟨a,ar⟩ ← role src ws v ls o.main valid
  let ⟨b,br⟩ ← role src ws v ls o.opened valid
  let dst : Source := ⟨v,ls,names,[a,b],o.source.objects,o.source.objectData⟩
  let ⟨kept⟩ ← needProof ((rolesMeaning v.format o.source.roles pairs == rolesMeaning v.format dst.roles [])=true) "original provider action conflicts with projected symbols or versions"
  return ⟨(o.source,dst),o.elected,elect_of_two same.1 pages origins linked objects data ar br,kept⟩
end ReadProjection
#print axioms ReadProjection.elected
