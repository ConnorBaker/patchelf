import ModeRoute
open Patchelf Elf ClassView
namespace Patchelf.Research.Growth
def observe (r : Except String α) : Except String {x // r=.ok x} :=
  match r with | .ok x => .ok ⟨x,rfl⟩ | .error e => .error e
private def present (r : Option α) (why : String) : Except String {x // r=some x} :=
  match r with | some x => .ok ⟨x,rfl⟩ | none => .error why
def evidence (why : String) (P : Prop) [Decidable P] : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error why

def sourceDispatch (v : View) (src raw : ByteArray) : Except String (Outer.Source v src raw) := do
  let ⟨refs,names⟩ ← observe (v.dynamicStrings src)
  let ⟨dyn,dy⟩ ← observe (v.section src ".dynamic")
  let ⟨pool,st⟩ ← observe (v.section src ".dynstr")
  let ⟨rs,rd⟩ ← observe (v.format.rows src dyn.file)
  let ⟨i,row⟩ ← observe (replacementRow rs ⟨pool.file.bytes src⟩ none raw)
  let ⟨old,name⟩ ← present ((StringTable.mk (pool.file.bytes src)).lookup
    (v.format.field src v.format.dynamic (dyn.file.pos+i*v.format.dynamic.size) .value)) "original path"
  let ⟨ix,selected⟩ ← observe (uniqueIndex v.sections (·.kind==11) "dynamic symbol table")
  let ⟨table,pos⟩ ← present v.sections[ix]? "original symbol table"
  let ⟨h⟩ ← evidence "source fast-path conditions" (old.size<raw.size ∧ v.format.field src v.format.header 0 .machine≠3 ∧
    refs.any (fun (t,_) => t==15 || t==29)=true ∧ linuxMips32 src=true ∧ table.file.len≠v.format.symbol.size)
  return ⟨⟨dyn,pool,rs,i,old,dy,st,rd,row,name,h.1,h.2.1⟩,refs,names,h.2.2.1,h.2.2.2.1,ix,table,selected,pos,h.2.2.2.2⟩


def route (src raw : ByteArray) (page : Nat) := do
  let ⟨v,hv⟩ ← observe (view src)
  let s ← sourceDispatch v src raw
  match h : StoredRunpath.read src with
  | .ok _ => throw "outside the MIPS reader profile"
  | .error _ => return PLift.up (fun force => Outer.dispatch s hv force h (page:=page))
end Patchelf.Research.Growth
