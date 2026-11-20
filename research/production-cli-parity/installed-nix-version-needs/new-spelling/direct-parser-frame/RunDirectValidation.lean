import DirectValidation
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI DirectFitting DirectParser

def parsedInput (src : ByteArray) :
    Except ParseError { e : ElfFile // Parse.parseHeader src = .ok e.header ∧ parseImage src = .ok e } :=
  match h : Parse.parseHeader src with
  | .error err => .error err
  | .ok hd => .ok ⟨base src hd,rfl,by unfold parseImage; rw [h]; rfl⟩

def main (args : List String) : IO Unit := do
  let [file,request] := args | throw (IO.userError "input request")
  let src ← IO.FS.readBinFile file
  let path ← IO.FS.readBinFile request
  let ⟨e,header,parsed⟩ ← IO.ofExcept ((parsedInput src).mapError reprStr)
  let some q := readSlotPlan {} src path e | throw (IO.userError "original writer qualification")
  let some ⟨_⟩ := DirectParser.checkOriginal q header parsed
    | throw (IO.userError "original source parser or validator resources")
  IO.println s!"source-qualified actual emitted parse + validation: file size {src.size}, path {q.slot.span.pos}, length {q.slot.span.len}"
