import FreeCell
import Original
open Patchelf Elf ClassView StoredNeeded CLI
namespace SourceWindow

private def satisfy (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

private def witnessLicense (src key : ByteArray) (ws : Words) (reads : List Span)
    (i : Fin src.size) (mask byte witness : UInt8) (source : Licensed src ws frame) :
    let template := emit src ws
    let j : Fin template.size := ⟨i,by simpa only [template,emit_size] using i.isLt⟩
    preferred template key j src[i] mask = some byte →
      Except String (PLift (Licensed src (cell i byte::ws) reads)) := by
  intro template j selected
  exact do
    let ⟨bit⟩ ← satisfy (witness &&& mask=src[i] &&& mask) "witness changes selected bits"
    let ⟨clear⟩ ← satisfy (FileByte.contains (template.set j witness).data key.data = false) "witness retains hash"
    let ⟨compatible⟩ ← satisfy (Licensed src (cell i witness::ws) reads) "witness changes a selector or neighboring byte"
    return ⟨by
      have absent : ¬ key.data.toList <:+: (template.set j witness).data.toList := by
        simpa only [← FileByte.infix_iff,Bool.not_eq_true] using clear
      obtain ⟨b,found,ok⟩ := preferred_licensed src key ws reads i mask (baseFromSource source compatible) ⟨witness,bit,absent,compatible⟩
      exact Option.some.inj (found.symm.trans selected) ▸ ok⟩

def certified (src text key : ByteArray) (va : Nat) (mask : UInt8) (witness : Option UInt8 := none) :
    Except String {out // proposal src text key va mask = .ok (some out) ∧
      checkFileContext {consumers := observers va mask key} src out = .ok ()} := do
  let ⟨above⟩ ← satisfy (va ≥ 31) "short virtual prefix"
  let ⟨v,hv⟩ ← marked (view src)
  let ⟨f,hf⟩ ← marked (identify src)
  let ⟨fmt⟩ ← satisfy (f = v.format) "view format differs"
  let ⟨(ls,ph),ha⟩ ← marked (InitialLoadTail.activation v src .glibcOpened)
  let ⟨area,ho⟩ ← marked (v.runtimeOrigin (some ls) src (va-31) 63)
  let ⟨size⟩ ← satisfy (area.len = 63) "different source window size"
  let ⟨room⟩ ← satisfy (area.pos+63 ≤ src.size) "source window not backed"
  let r : Backed src va area.pos := ⟨v,ls,ph,fmt ▸ hf,hv,ha,by simpa only [←size] using ho,room⟩
  let ⟨some roles,hr⟩ ← marked (pathNameSource src) | throw "no source roles"
  let some row := roles.linked[0]?.bind (fun owner => owner.rows.find? (·.1 == 14))
    | throw "missing original SONAME index"
  let ⟨p,hp⟩ ← marked (MappedPathSet.prepare src roles 29 true text.isEmpty)
  let ⟨resources⟩ ← common p src text row.2
  let ws := PathIndex.words p.format (p.sites.toList.map (fun site => (site,row.2))) ++ p.fixed
  have sourceRows : Licensed src ws p.reads := resources.2
  let file := emit src ws
  let i : Fin file.size := ⟨area.pos+31,by simp [file]; omega⟩
  let old := src[area.pos+31]'(by omega)
  match selected : preferred file key i old mask with
  | none => throw "no admissible value on this stored template"
  | some byte => do
    let _ : Decidable (rights r ((⟨i,1⟩,⟨#[byte]⟩)::ws)) := by unfold rights; infer_instance
    let ⟨license⟩ ← match witness with
      | none => satisfy (rights r ((⟨i,1⟩,⟨#[byte]⟩)::ws)) "assignment changes a selector or neighboring byte"
      | some value => witnessLicense (frame:=p.reads) src key ws _ ⟨area.pos+31,by omega⟩ mask byte value sourceRows selected
    have predicted := original_observers (key:=key) (mask:=mask) (byte:=byte)
      (roles:=roles) (p:=p) (picked:=p.sites.toList.map (fun site => (site,row.2))) r above hr hp resources
    return ⟨file.set i byte,by
      change preferred file key i old mask = some byte → rights r ((⟨i,1⟩,⟨#[byte]⟩)::ws) →
        (proposal src text key va mask = .ok (some (file.set i byte)) ∧
        checkFileContext {consumers := observers va mask key} src (file.set i byte) = .ok ()) at predicted
      exact predicted selected license⟩

def report (src text key : ByteArray) (va : Nat) (mask : UInt8) (dest : String) (witness : Option UInt8 := none) : IO Unit := do
  match certified src text key va mask witness with
  | .error e => IO.println ("refused "++e)
  | .ok result =>
    IO.FS.writeBinFile dest result.val
    IO.println s!"licensed {result.val.size} bytes"

end SourceWindow
#print axioms SourceWindow.certified
