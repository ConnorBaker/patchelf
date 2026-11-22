import Common
import DirectRetention
open Patchelf Elf ClassView MappedPathSet StoredNeeded
namespace AddPublication
private abbrev marked (r : Except String α) : Except String {x // r=.ok x} := MonadAttach.attach (m := ExceptT String Id) r

private def present (x : Option α) : Except String {a // x=some a} :=
  match x with | some a => .ok ⟨a,rfl⟩ | none => .error "no path field"

/-- An actual stored SET candidate. Source role and SONAME election precede all assignment checks. -/
def fromPool (src raw : ByteArray) (s : PathNameSource) :
    Except String {out // stored src s 29 raw=.ok out} := do
  let some i := s.linked[0]?.bind (fun owner => (owner.rows.find? (·.1==14)).map Prod.snd)
    | throw "no original SONAME"
  let ⟨v,orig⟩ ← marked (view src)
  let ⟨f,ident⟩ ← marked (identify src)
  let ⟨p,pp⟩ ← marked (prepare src s 29 true raw.isEmpty)
  let ⟨first,fr⟩ ← present p.sites[0]?
  let ⟨valid⟩ ← SourceWindow.common p src raw i
  let ws := PathIndex.words p.format (p.sites.toList.map (fun x => (x,i))) ++ p.fixed
  if metadata : Licensed src ws (DormantFrame.footprint src f) then
    let ⟨good⟩ ← RetainedDirect.original src ws v orig ((DormantFrame.view_emit_footprint _ _ _ ident metadata).trans orig)
    return ⟨emit src ws,by
      have chosen := assignPathIndices_useful (linked:=first.field) (initial:=first.old) valid
      have retained := good.1
      simp only [ws] at retained
      simp [MappedPathSet.stored,pp,fr,chosen,retained,ws,bind,Except.bind,pure,Except.pure]⟩
  else throw "changed original ELF metadata"
end AddPublication
