import QualifiedOccupied
open Patchelf.Research.OccupiedPath

def qualifiedCase (file text dest : String) (watch : Option (Fin 8)) : IO Unit := do
  let src ← IO.FS.readBinFile file
  let raw ← IO.FS.readBinFile text
  let h ← IO.ofExcept (availableAt src raw watch)
  let result := realizeAt src raw watch
  have success := usefulAt h
  match eq : result with
  | .ok out =>
    have _established : EffectAt src raw out h.packet.a.refs watch := by
      obtain ⟨w,run,meaning⟩ := success
      exact Except.ok.inj (run.symm.trans eq) ▸ meaning
    IO.FS.writeBinFile dest out
  | .error msg => throw (IO.userError msg)

#eval (show IO Unit from do
  let input ← IO.getEnv "OCCUPIED_INPUT"
  let raw ← IO.getEnv "OCCUPIED_REQUEST"
  let out ← IO.getEnv "OCCUPIED_OUTPUT"
  let lane ← IO.getEnv "OCCUPIED_LANE"
  let watch ← match lane with
    | none => pure none
    | some s => do
      let some n := s.toNat? | throw (IO.userError "non-numeric lane")
      if h : n < 8 then pure (some (⟨n,h⟩ : Fin 8)) else throw (IO.userError "lane ≥ 8")
  qualifiedCase input.get! raw.get! out.get! watch)
