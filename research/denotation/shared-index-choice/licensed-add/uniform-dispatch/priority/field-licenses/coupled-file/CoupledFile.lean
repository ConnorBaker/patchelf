import Stage
import OldAreas

open Patchelf Elf CLI ClassView StoredNeeded EarlierRoot PrefixAdd
namespace CoupledAdd
attribute [local irreducible] addPathRequest? BootstrapPrefix.eligible parse view checkAppendReady
    BootstrapPrefix.oldAreas BootstrapPrefix.observed MappedPathSet.objectProtectionAt commitPrepared coupledAdd?
private theorem liftOk {e : Except String α} (h : e=.ok x) (w : Void IO.RealWorld) :
    IO.ofExcept e w=.ok x w := by rw [h];rfl
private theorem mapOk {e : Except ε α} (h : e=.ok x) (f : ε → String) : e.mapError f=.ok x := by rw [h];rfl

private theorem basePure (x : α) : (liftM (EIO.toBaseIO (pure x : IO α)) : IO (Except IO.Error α)) =
    pure (.ok x) := rfl
private theorem mapPure (f : α → β) (x : α) : f <$> (pure x : IO α) = pure (f x) := rfl
private theorem bindPure (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl

theorem file {arg src} {dest path : String} (o : Original src arg dest path)
    (coupled : coupledAdd? (args arg dest path) src=some (s,operand))
    (roots : BootstrapPrefix.oldAreas src = .ok areas)
    (enrolled : MappedPathSet.objectProtectionAt src s (.ok [o.r.original.pht]) = .ok keep)
    (prior : stage (args arg dest path) {outputPath:=some dest} src o.parsed.elf o.r.original o.text [] [] = pure (raw,none))
    (first : (checkAppendReady src raw o.parsed.elf s (fun _ => o.text) o.text).isOk = false)
    (next : stage (args arg dest path) {outputPath:=some dest} src o.parsed.elf o.r.original o.text [] keep = pure (out,none))
    (checked : (checkAppendReady src out o.parsed.elf s (fun _ => o.text) o.text).isOk = true)
    (held : ((do return (← BootstrapPrefix.observed src areas) == (← BootstrapPrefix.observed out areas)).toOption)=some true)
    (w w' : Void IO.RealWorld) (input : IO.FS.readBinFile ⟨path⟩ w=.ok src w') :
    flagFile (args arg dest path) {outputPath:=some dest} ⟨path⟩ [] w =
      commitPrepared (args arg dest path) {outputPath:=some dest} ⟨path⟩ src (out,none) w' := by
  conv => lhs; whnf; arg 2; rw [input]
  conv => lhs; whnf; arg 3; tactic =>
    apply (fun (b : Bool) (h : b=true) => (Subsingleton.elim _ _ : instDecidableEqBool b true=.isTrue h))
    simp [args,FlagArgs.pathValue,List.lookup,o.eligible]
  conv => lhs; whnf; arg 2; rw [liftOk (mapOk o.source _)]
  conv => lhs; whnf; rw [o.request]
  conv => lhs; whnf; arg 2; rw [liftOk o.r.originalView]
  conv => lhs; whnf; arg 3; tactic =>
    apply (fun (b : Bool) (h : b=true) => (Subsingleton.elim _ _ : instDecidableEqBool b true=.isTrue h))
    simp [o.ordinary]
  conv => lhs; whnf; rw [o.operand]
  conv => lhs; whnf; rw [coupled]
  simp only [o.eligible,ite_true]
  unfold stage at prior next
  rw [prior]
  simp only [basePure,mapPure,bindPure,first,Bool.false_eq_true,ite_false,enrolled]
  simp only [bindPure] at next
  rw [next]
  repeat rw [basePure]
  simp only [bindPure,checked,Bool.true_and,roots,List.append_nil]
  have ok : (do
      let as ← (Except.ok areas : Except String (List Span))
      return (← BootstrapPrefix.observed src as) == (← BootstrapPrefix.observed out as)).toOption == some true := by
    change ((do return (← BootstrapPrefix.observed src areas) == (← BootstrapPrefix.observed out areas)).toOption == some true) = true
    rw [held]; rfl
  rw [if_pos ok]
  change EST.bind (commitPrepared (args arg dest path) {outputPath:=some dest} ⟨path⟩ src (out,none)) _ w' = _
  cases h : commitPrepared (args arg dest path) {outputPath:=some dest} ⟨path⟩ src (out,none) w' <;> simp only [EST.bind,h] <;> rfl
end CoupledAdd
