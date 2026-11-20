import GrowingCaller
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace OriginalComparison.ForceCLI
def historicalLiteral (text dest file : String) : Prop :=
  text.contains '�' = false ∧ text.startsWith "@" = false ∧ dest.startsWith "@" = false ∧ dest ≠ "" ∧
  file ≠ "--help" ∧ file ≠ "-h" ∧ file ≠ "--version" ∧ file ≠ "--replace-needed" ∧
  file ∉ switches ∧ file ∉ operands

def historicalPublishes (text dest file : String) (src out : ByteArray) (force : Bool := true) : Prop :=
  ∃ next : Bool → ByteArray → IO Unit,
    (∀ dbg, flagFile (args text.toUTF8 dest #[file] force) (singleOptions dest dbg force) ⟨file⟩ =
      (IO.FS.readBinFile ⟨file⟩ >>= next dbg)) ∧
    runFlags (ForceArgs.argv text dest file force) true =
      runOne file (fun dbg bytes => if bytes = src then (do output ⟨dest⟩ out; warning src out) else next dbg bytes)
theorem literal_same : historicalLiteral = Literal := rfl
theorem publishes_same : historicalPublishes = Publishes := rfl
end OriginalComparison.ForceCLI
open Patchelf Patchelf.Elf Patchelf.CLI ClassView MappedPathSet Encoder FileTrailer
open OriginalComparison.ForceCLI
namespace FixedOrigin.Normal
def historicalCore (src text : ByteArray) : Except String (Core src text) := do
  let a ← resources {} src text
  let route ← Normal.route a
  let start ← Normal.start a
  let view ← readView a.table.placed
  let os ← OS.capture src a.table.placed a.r.start (a.r.stop-a.r.start) view
  return ⟨a,route,start,view,os⟩
theorem original_domain : historicalCore = core := rfl
end FixedOrigin.Normal
#print axioms OriginalComparison.ForceCLI.publishes_same
#print axioms FixedOrigin.Normal.original_domain
