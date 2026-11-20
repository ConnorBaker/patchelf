import MipsLinked
namespace Patchelf.Elf.ClassView.MipsPrelude
open StoredNeeded

structure Geometry (src : ByteArray) (ws : Words) (v : View) (worlds : Worlds) where
  names : Section
  dyn : Section
  pool : Section
  ident : identify src = .ok v.format
  selected : view src = .ok v
  elected : phtWorlds v (fields v src v.pht.pos) .both = .ok worlds
  shstr : v.sections[v.names]? = some names
  dynamic : v.section src ".dynamic" = .ok dyn
  strtab : v.section src ".dynstr" = .ok pool
  frame : Licensed src ws (support src v worlds)
  linked : Licensed src ws (linkedReads v names dyn pool)

def capture (src : ByteArray) (ws : Words) (v : View) (worlds : Worlds)
    (selected : view src = .ok v) (elected : phtWorlds v (fields v src v.pht.pos) .both = .ok worlds) :
    Except String (Geometry src ws v worlds) := do
  match shstr : v.sections[v.names]? with
  | none => throw "no source section names"
  | some names =>
    match dynEq : v.section src ".dynamic", strEq : v.section src ".dynstr" with
    | .ok dyn, .ok pool =>
      match hi : identify src with
      | .ok f =>
        if eq : f.wide = v.format.wide ∧ f.msb = v.format.msb then
          if h : Licensed src ws (support src v worlds) then
            if l : Licensed src ws (linkedReads v names dyn pool) then
              return ⟨names,dyn,pool,(by cases f; cases hf : v.format; simp_all),selected,elected,shstr,dynEq,strEq,h,l⟩
            else throw "nominal dynamic strings share changed bytes"
          else throw "MIPS loader metadata shares changed bytes"
        else throw "source formats disagree"
      | .error e => throw e
    | .error e, _ | _, .error e => throw e

end Patchelf.Elf.ClassView.MipsPrelude
