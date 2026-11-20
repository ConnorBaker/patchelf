import HashResourceCheck
import PathlessPoolPrefix
open ElfDenotation Growth LocalRoles RoleCore NameOnly.RuntimeCore DirectBoundary GapInsertion TypedGapInsertion

def main (args : List String) : IO Unit := do
  let [_mode,_role,file,value,_target] := args | throw (IO.userError "ready|set adjacent|jmprel INPUT TEXT OUTPUT")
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
    IO.println s!"placement={sourcePlacement? true src before .runpath t rx rw relro dyn ri wi li di sym got ss ps}"
    let ranges ← IO.ofExcept (UsefulSuccess.hashSpans src before)
    IO.println s!"hash ranges={repr ranges}"
    if pp : sourcePlacement? true src before .runpath t rx rw relro dyn ri wi li di sym got ss ps then
      IO.println s!"source hash resources={hashResourceCheck (sourcePlacement_iff.mp pp)}"
