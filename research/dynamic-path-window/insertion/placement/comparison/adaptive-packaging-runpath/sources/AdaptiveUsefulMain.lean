import AdaptivePackagingRunpath
open ElfDenotation Growth LocalRoles RoleCore
local instance : RelocationNames.QueryPolicy := RelocationNames.aarch64Names

def main (args : List String) : IO Unit := do
  let [file,request] := args | throw (IO.userError "INPUT TEXT")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile file)
  let bs := request.toUTF8.data.toList
  if h : ∀ b∈bs,b≠0 then
    let text : Text := ⟨bs,h⟩
    let p ← IO.ofExcept (RelocationNames.prepare src)
    let c ← IO.ofExcept (SymbolRunpathChoice.capture src)
    let captured ← IO.ofExcept (MonadAttach.attach (PackageVersions.captureAt src p.input))
    let candidate ← IO.ofExcept (PlacedPoolChoice.choose src text
      (PlacedSymbolChoice.guard c (PlacedSequence.extra p captured.val)))
    let ready : PlacedSequence.Ready src text := ⟨p,c,captured.val,captured.property,candidate⟩
    have useful : AdaptivePackagingRunpath.Useful src text := Or.inr ⟨ready⟩
    have promised := AdaptivePackagingRunpath.useful useful
    match hit : AdaptivePackagingRunpath.run src text with
    | .ok result => IO.println s!"literal original-source Useful; candidate={candidate.idx}; actual={result.policy}"
    | .error err =>
      have impossible : False := by
        obtain ⟨r,yes⟩ := promised
        rw [hit] at yes
        contradiction
      False.elim impossible
  else throw (IO.userError "NUL")
