import ParseSlot
open Patchelf.Elf Patchelf.Elf.Encoder Patchelf.Research.FittingSlot Patchelf.Elf.StoredNeeded

def qualifyParse (a : Accepted src text e mode) (w : Wire a) :
    Except String (PLift (∃ pe, parse (emit src a.words) = .ok pe ∧ pe.elf =
      putPool e a.pool ⟨rewritePathRange a.typed.dynstr.bytes a.start a.stop text⟩ ∧
      validateBytes (emit src a.words) = .ok ())) := do
  let some ⟨v⟩ := originalValidation e | throw "original ELF validator resources"
  let some ⟨h⟩ := fact e.spliceRegionsDisjoint | throw "original encoder regions"
  let ⟨pre⟩ ← VersionSupport.MovedParse.encoding? e (syncDtStrszInFile_eq_id _ a.before.coherent) h
  let some ⟨initial⟩ := fact (a.typed.dynstr.bytes[0]? = some 0) | throw "original initial NUL"
  let some ⟨spare⟩ := fact (0 < a.start) | throw "original slot begins at zero"
  return ⟨w.parse_valid a v pre initial spare⟩

def main (args : List String) : IO Unit := do
  let [path,req] := args | throw (IO.userError "source request")
  let b ← IO.FS.readBinFile path
  let text ← IO.FS.readBinFile req
  let e := (← IO.ofExcept ((parse b).mapError reprStr)).elf
  let some a := original b text e false | throw (IO.userError "original outside fitting family")
  let some ⟨w⟩ := physical a | throw (IO.userError "original physical resources")
  let _ ← IO.ofExcept (qualifyParse a w)
  IO.println s!"source-qualified emitted parse + validation slot=[{a.start},{a.stop}] originalBytes={b.size}"
