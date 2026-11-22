import SegmentGeometry
open Patchelf Elf ClassView StoredNeeded MappedPathSet PoolSource SegmentGeometry
def main (args : List String) : IO Unit := do
  let [oldName, newName, mode] := args | throw (IO.userError "old new mode")
  let a ← IO.FS.readBinFile oldName
  let b ← IO.FS.readBinFile newName
  let pe ← IO.ofExcept ((parse b).mapError reprStr)
  let h ← IO.ofExcept ((Parse.parseHeader a).mapError reprStr)
  let e := decoded a h
  let changed := match mode with
    | "interp" => [64+4*56+8,h.shoff.val+23*64+24]
    | "load" => [64+56+16]
    | _ => [64+56+24]
  let ws : Words := changed.map fun p => (⟨p,8⟩,b.extract p (p+8))
  unless emit a ws==b do throw (IO.userError "schedule does not produce supplied file")
  let anyProgram := decide (∀ i : Fin h.phnum.toNat, Program (Preserves a ws) a h i.val)
  let selected := decide (∀ i : Fin h.shnum.toNat, e.interpIdx=some i.val ∨ e.dynamicIdx=some i.val →
    Preserves a ws (h.shoff.val+i.val*64+24) 8)
  let orig := validateImageSections a e
  let actual := validateImageSections b pe.elf
  let x := 64+56+16
  let exact : Span × ByteArray := (⟨x,8⟩,a.extract x (x+8))
  let bad : Span × ByteArray := (⟨x,8⟩,ByteArray.mk (Array.replicate 8 255))
  IO.println s!"{mode} original={repr orig} emitted={repr actual} program={anyProgram} selectedSection={selected} originalFirst={decide (Preserves a [exact,bad] x 8)} conflictingFirst={decide (Preserves a [bad,exact] x 8)}"
