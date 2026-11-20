import PackagingRunpath
import QualifyRunpath
open ElfDenotation Growth LocalRoles RoleCore
instance : RelocationNames.QueryPolicy := RelocationNames.aarch64Names

private def admit (src : Buffer) (text : Text) :
    Except String (PLift (PackagingRunpath.Useful src text) × String) :=
  match RelocationNames.qualifyWith src PackageVersionRunpath.permits text false with
  | .ok ready => .ok (⟨Or.inl ⟨ready⟩⟩,"stored")
  | .error first =>
    match RelocationNames.qualifyWith src PackageVersionRunpath.permits text true with
    | .ok ready => .ok (⟨Or.inl ⟨ready⟩⟩,"fresh")
    | .error second =>
      match PackageVersions.qualifyPackageSequence src text EagerPlaced.policy with
      | .ok ready => .ok (⟨Or.inr ⟨ready⟩⟩,"rehome")
      | .error last => .error (first ++ "; " ++ second ++ "; " ++ last)

def main (args : List String) : IO Unit := do
  let [input,value] := args | throw (IO.userError "INPUT TEXT")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let raw := value.toUTF8.data.toList
  if good : ∀ b ∈ raw, b≠0 then
    let text : Text := ⟨raw,good⟩
    let (proof,branch) ← IO.ofExcept (admit src text)
    have success := PackagingRunpath.useful proof.down
    match ran : PackagingRunpath.run src text with
    | .ok result => IO.println s!"literal Useful={branch};actual run={repr result.sequence.placement}"
    | .error _ => return False.elim (by obtain ⟨r,h⟩ := success; simp [ran] at h)
  else throw (IO.userError "embedded NUL")
