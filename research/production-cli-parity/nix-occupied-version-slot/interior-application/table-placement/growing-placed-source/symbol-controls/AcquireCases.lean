import TraceAcquire
import SymbolEndpoints
import GrowingPathSource
import OwnedExtent
import FillProof
import Patchelf.CLI
open Patchelf Patchelf.Elf Patchelf.Elf.Encoder Patchelf.CLI FixedOrigin
private def requireResource (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg
def main (args : List String) : IO Unit := do
  let path :: files := args | throw (IO.userError "expected path and source files")
  for f in files do
    let src ← IO.FS.readBinFile f
    let run : Except String String := do
      let ⟨e,_⟩ ← (parse src).mapError reprStr
      let text := path.toUTF8
      unless !(e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF)) do throw "version definitions"
      let tv ← (Adapter.ofElfFile e).mapError reprStr
      let #[row] := (e.dynamic.getD #[]).filter (·.isRpathish) | throw "multiple original path rows"
      let slot := exclusiveSlotAt? src e tv row none (some text)
      let .inr changed := realizePathSlot src tv false text slot | throw "fitting path"
      let t ← preparePathTable none e (Adapter.toElfFile e changed)
      let input := FileTrailer.split src e
      let #[r] := input.holes.filter (FileTrailer.hasData src) | throw "no single gap"
      let ⟨ord⟩ ← requireResource (r.start ≤ r.stop) "ordering"
      let ⟨old⟩ ← requireResource (r.stop ≤ src.size) "source room"
      let ⟨cl⟩ ← requireResource (Clear t r) "overlap"
      let m ← readView t
      let raw ← GrowingNames.SymbolTrace.acquireEncoded m
      let placed ← GrowingNames.SymbolTrace.acquirePlanned m src r ord old cl
      let orig ← GrowingNames.SymbolTrace.acquireOriginal src
      let _ ← GrowingNames.SymbolTrace.compare text orig.obs raw.obs
      let _ ← GrowingNames.SymbolTrace.compare text orig.obs placed.obs
      return reprStr (orig.value.symbols.size, orig.value.linked.size, orig.value.worlds.map (fun w => (w.1,w.2.length)))
    IO.println s!"{f}: {repr run}"
