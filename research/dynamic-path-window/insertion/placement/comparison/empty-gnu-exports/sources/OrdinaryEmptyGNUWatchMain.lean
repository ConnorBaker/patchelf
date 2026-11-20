import EmptyGNUUseful
import QualifyInsertion
import PathlessPoolPrefix
import NamedScheduleSuccess
open ElfDenotation Growth LocalRoles RoleCore NameOnly.RuntimeCore DirectBoundary GapInsertion TypedGapInsertion

def main (args : List String) : IO Unit := do
  let [mode,role,file,value,target] := args | throw (IO.userError "ready|set adjacent|jmprel INPUT TEXT OUTPUT")
  let policy : InsertionContext.WatchPolicy ← match role with
    | "adjacent" => pure .adjacent | "jmprel" => pure .jmprel
    | _ => throw (IO.userError "unknown watch")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile file)
  let before ← IO.ofExcept (readBoundary src)
  let one (p : Program → Bool) := match before.image.programs.zipIdx.filter (fun (x,_) => p x) with
    | [role] => Except.ok role | _ => Except.error "program selection"
  let (rx,ri) ← IO.ofExcept (one (fun p => p.kind.val == 1 && p.flags.val == 5))
  let (rw,wi) ← IO.ofExcept (one (fun p => p.kind.val == 1 && p.flags.val == 6))
  let (relro,li) ← IO.ofExcept (one (fun p => p.kind.val == 0x6474e552))
  let (dyn,di) ← IO.ofExcept (one (fun p => p.kind.val == 2))
  let (sym,got,ss) ← IO.ofExcept (PathWindowEdit.qualifiedSites src before)
  let ps ← IO.ofExcept (PathWindowEdit.poolSectionSite src before)
  let raw := value.toUTF8.data.toList
  if clean : ∀ i ∈ raw, i ≠ 0 then
    let t : Text := ⟨raw,clean⟩
    if h : sourcePlacement? true src before .runpath t rx rw relro dyn ri wi li di sym got ss ps then
      let evidence ← IO.ofExcept (qualifyUseful h policy)
      let inherited := evidence.2.down
      have sourceGNU : ∃ old, GNURoleQuery.observe before.hash (GNURoleQuery.roles before.image) = .ok old := by
        cases present : before.hash.gnu with
        | none => exact inherited.oldGNU
        | some payload =>
          by_cases clear : GNURoleQuery.emptyBuckets (SelectedHash.gnuTable before.hash.symbols.length payload) = true
          · exact GNURoleQuery.zero_buckets_useful present clear
          · exact inherited.oldGNU
      let strengthened := {inherited with oldGNU := sourceGNU}
      have _success := realize_useful h evidence.1 strengthened
      if mode == "ready" then IO.println s!"source Useful; GNU empty={before.hash.gnu.any (fun payload => GNURoleQuery.emptyBuckets (SelectedHash.gnuTable before.hash.symbols.length payload))};watch={evidence.1.address},{evidence.1.size}"
      else if mode == "set" then
        let result ← IO.ofExcept (TypedGapInsertion.realizeFor src (some (.runpath,t)) policy)
        IO.FS.writeBinFile target result.val.toByteArray
      else throw (IO.userError "unknown action")
    else throw (IO.userError "placement refused")
