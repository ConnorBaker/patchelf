import OriginalDomain
import Original
open Patchelf Elf ClassView Fields Patchelf.Research.Growth Patchelf.Research.Growth.Outer
private def fromSome (x : Option α) : Except String {v // x=some v} :=
  match x with | some a => .ok ⟨a,rfl⟩ | none => .error "missing source declaration"
private def read (x : Except String α) : Except String {v // x=.ok v} :=
  match x with | .ok v => .ok ⟨v,rfl⟩ | .error e => .error e

def source (o : Origins) (src text : ByteArray) (refs : Array (Nat × ByteArray))
    (page : Nat) (h : SourceLayout o src text refs page) : Except String (Source o.v src text) := do
  let ⟨rs,hr⟩ ← read (o.f.rows src o.dyn.file)
  let ⟨i,hi⟩ ← read (replacementRow rs ⟨o.pool.file.bytes src⟩ none text)
  let ⟨old,hOld⟩ ← fromSome ((StringTable.mk (o.pool.file.bytes src)).lookup (o.row src i .value))
  if hw : old.size < text.size then
    if hm : linuxMips32 src=true then
      if hp : refs.any (fun (t,_) => t==15 || t==29)=true then
        let ⟨ix,hix⟩ ← read (uniqueIndex o.v.sections (·.kind == 11) "dynamic symbol table")
        let ⟨tab,ht⟩ ← fromSome o.v.sections[ix]?
        if hs : tab.file.len ≠ o.f.symbol.size then
          return ⟨⟨o.dyn,o.pool,rs,i,old,h.dynamic,h.strings,hr,hi,hOld,hw,by change o.f.field src o.f.header 0 .machine ≠ 3; rw [h.machine]; decide⟩,
            refs,h.roles,hp,hm,ix,tab,hix,ht,hs⟩
        else throw "single-symbol table"
      else throw "path absent"
    else throw "architecture"
  else throw "request fits"

def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let o ← IO.ofExcept (elect src)
    let refs ← IO.ofExcept (o.v.dynamicStrings src)
    for name in ["/nonexistent","/nonexistent:$ORIGIN/libs"] do
      let text := name.toUTF8
      let ⟨h⟩ ← IO.ofExcept (qualify o src text refs 4096)
      match source o src text refs 4096 h with
      | .error "request fits" =>
        unless text == "/nonexistent".toUTF8 do throw (IO.userError "unexpected fitting input")
        let actual ← IO.ofExcept (setClassPath src text true none 4096 false)
        let slot ← IO.ofExcept (replaceSlot src text true 4096 none true)
        unless actual == src && slot == src do throw (IO.userError "earlier identity differs")
        IO.println (name,"qualified layout; actual slot and public identity")
      | .error e => throw (IO.userError e)
      | .ok s =>
        let ⟨(a,rs),pre⟩ ← IO.ofExcept (read (preflight o.v src))
        if kept : covered a rs then
          have hr : refs=s.refs := Except.ok.inj (h.roles.symm.trans s.strings)
          have _reached := publicFromOriginal o s (hr ▸ h) pre kept
          IO.println (name,s.old.size,text.size,s.table.file.len,o.f.symbol.size,a.len,"qualified outer and cleanup")
        else throw (IO.userError "uncovered source path")
