import PhysicalSlot
open Patchelf.Elf Patchelf.Elf.Adapter Patchelf.Elf.Encoder Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Research.PoolFactor Patchelf.Research.FittingSlot
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
def main (args : List String) : IO Unit := do
  let [input,request] := args | throw (IO.userError "input request")
  let src ← IO.FS.readBinFile input
  let text ← IO.FS.readBinFile request
  let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
  let some a := original src text e false |
    match ofElfFile e with
    | .error _ => IO.println "typedOriginal=false ofElfFile=false"
    | .ok v => IO.println s!"typedOriginal=false ofElfFile=true exclusiveSlot={(exclusivePath? src e v none (some text)).isSome} certified={(certify e v).isSome}"
    return
  let old := e.sections[a.pool]'a.before.pool.inside
  IO.println s!"typedOriginal=true physical={ (physical a).isSome } content={decide (old.content = .strtab a.typed.dynstr.toTable)} encodeIdentity={encodeBody e == src} poolIdentity={a.typed.dynstr.bytes == (Span.mk old.offset.val a.typed.dynstr.size).bytes src} backed={decide (old.offset.val+a.typed.dynstr.size ≤ src.size)} separated={(e.sections.toList.drop (a.pool+1)).all (fun s => decide (Separated (encodedFileSize e) a.span.pos a.span.len s))}"
