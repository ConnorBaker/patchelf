import Ranked
open Patchelf.Elf ResolutionCache.Phases
def main : IO Unit := do
  let .ok e := parseImage (← IO.FS.readBinFile "/bin/true") | throw (IO.userError "parser")
  let some row := e.sections[0]? | throw (IO.userError "missing base row")
  let bad : Section := { row with content := .raw Layout.ShType.SHT_SYMTAB (by decide) ⟨#[0]⟩ }
  let e := { e with sections := #[row,row,bad] }
  let note := 1
  let base : ByteArray := ⟨Array.replicate (3*64) 0⟩
  let patch (b : ByteArray) (j value : Nat) :=
    Encoder.splice (Encoder.splice b (64*j+8) (Writer.writeU64 0x40)) (64*j+44) (Writer.writeU32 value.toUInt32)
  let add := fun (seen loc : Nat) (_ : ByteArray) => seen+loc+1
  let a := patch base 0 2
  let later := patch a 2 1
  let symErr := "cache removal requires whole ELF64 symbol rows"
  let rowErr := "cache removal conflicts with a declared sh_info section reference"
  let finish := fun (x : Nat × Bool) => do
    let y ← symbolRows add (fun _ _ => 0) (fun _ _ => 0) e note x.1
    unless x.2 do throw "cache sh_info transport conflicts with an independently declared payload"
    pure y
  for f in [@sectionRows Nat,@rankedSectionRows Nat] do
    let .ok (66,false) := f add e a note 0 0 | throw (IO.userError "deferred conflict")
    for (src,msg) in [(a,symErr),(later,rowErr)] do
      let .error diag := (f add e src note 0 0 >>= finish) | throw (IO.userError "unreported diagnostic")
      unless diag == msg do throw (IO.userError diag)
    let .ok (195,true) := f add e base 3 0 0 | throw (IO.userError "external note should keep three rows")
  IO.println "both loops: equal rows recorded; sticky conflict; later row error; symbol error before deferred conflict; external note keeps all"
