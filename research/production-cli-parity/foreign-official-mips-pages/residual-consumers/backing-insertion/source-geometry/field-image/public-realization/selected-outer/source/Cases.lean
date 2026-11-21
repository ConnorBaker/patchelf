import Transfer
set_option maxHeartbeats 2000000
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

private instance : DecidableEq ByteArray := fun a b => decidable_of_iff (a.data=b.data) (by cases a; cases b; simp)
def main (args : List String) : IO Unit := do
  let [file,dest] := args | throw (IO.userError "source,dest")
  let src ← IO.FS.readBinFile file
  for (label,raw) in [("normal","/nonexistent:$ORIGIN/libs".toUTF8),("X","$ORIGIN/libs".toUTF8.push 0++"X".toUTF8),("Y","$ORIGIN/libs".toUTF8.push 0++"Y".toUTF8)] do
    let ⟨v,hv⟩ ← IO.ofExcept (observe (view src))
    let source ← IO.ofExcept (sourceDispatch v src raw)
    let ⟨cleaned,hc⟩ ← IO.ofExcept (observe (mipsPathSource v src false))
    let ⟨out,allocated⟩ ← IO.ofExcept (observe (insertDynamicString cleaned raw 15 false none 4096 false true (mipsPath:=true)))
    let ⟨old,hist⟩ ← IO.ofExcept (observe (SelectedOuter.priorGrowth src raw 15 (fun _ => .ok out)))
    let ⟨same⟩ ← IO.ofExcept (evidence "historical continuation differs" (old=out))
    have final : setClassPath src raw true none 4096 false=.ok out :=
      SelectedOuter.public_from_allocator source hv hc (fun _ => .ok out) allocated (same ▸ hist)
    let actual ← IO.ofExcept (setClassPath src raw true none 4096 false)
    unless actual==out do throw (IO.userError "selected public mismatch")
    let _ := final
    IO.FS.writeBinFile (dest++"."++label) out
    IO.println (label,out.size)
end Patchelf.Research.Growth
open Patchelf.Research.Growth in
 def main := Patchelf.Research.Growth.main
