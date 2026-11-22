import Ready
open Patchelf Elf CLI ClassView StoredNeeded EarlierRoot
namespace PrefixAdd
attribute [local instance] ClassView.byteArrayLawfulBEq
attribute [local irreducible] addPathRequest? BootstrapPrefix.insert BootstrapPrefix.eligible pathBytes
    validateBytes parse commitPrepared view Run.dynStrings retainRuntimeRelocations
private theorem ioLeft (x : α) (k : α → IO β) : (pure x >>= k) = k x := rfl
private theorem liftOk {e : Except String α} (h : e=.ok x) (w : Void IO.RealWorld) :
    IO.ofExcept e w=.ok x w := by rw [h];rfl
private theorem mapOk {e : Except ε α} (h : e=.ok x) (f : ε → String) : e.mapError f=.ok x := by rw [h];rfl
theorem file (q : Offer src text) (r : Ready q arg dest name opts) (before after : ParsedElf) (set : FlagArgs)
    (enters : BootstrapPrefix.eligible src=true) (parsed : parse src=.ok before)
    (req : addPathRequest? (args arg dest name) src before.elf=some (.uniform set))
    (ordinary : set.ordinaryPathSet=true) (force : opts.forceRpath=false) (operand : set.pathValue "--set-rpath"=some text)
    (valid : validateBytes (emit src q.ws)=.ok ()) (target : parse (emit src q.ws)=.ok after)
    (rp : Run.dynStrings after.elf .rpath=.ok []) (run : Run.dynStrings after.elf .runpath=.ok [text])
    (deps : ∀ t ∈ [DynTag.needed,.soname], ∃ ls, Run.dynStrings before.elf t=.ok ls ∧ Run.dynStrings after.elf t=.ok ls)
    (rel : retainRuntimeRelocations src (emit src q.ws)=.ok ()) (w w' : Void IO.RealWorld)
    (input : IO.FS.readBinFile ⟨name⟩ w=.ok src w') :
    flagFile (args arg dest name) opts ⟨name⟩ [] w = commitPrepared (args arg dest name) opts ⟨name⟩ src (emit src q.ws,none) w' := by
  conv => lhs; whnf; arg 2; rw [input]
  conv =>
    lhs; whnf; arg 3
    tactic =>
      apply (fun (b : Bool) (h : b=true) => (Subsingleton.elim _ _ : instDecidableEqBool b true=.isTrue h))
      simp [args,FlagArgs.pathValue,List.lookup,enters]
  have done := r.prepared
  unfold update at done
  obtain ⟨ns,n1,n2⟩ := deps .needed (by simp)
  obtain ⟨ss,s1,s2⟩ := deps .soname (by simp)
  conv => lhs; whnf; arg 2; rw [liftOk (mapOk parsed _)]
  conv => lhs; whnf; rw [req]
  conv => lhs; whnf; arg 2; rw [liftOk r.originalView]
  conv => lhs; whnf; arg 3; tactic =>
    apply (fun (b : Bool) (h : b=true) => (Subsingleton.elim _ _ : instDecidableEqBool b true=.isTrue h))
    simp [ordinary,force]
  conv => lhs; whnf; rw [operand]
  conv => lhs; whnf; arg 2; rw [liftOk r.read]
  conv => lhs; whnf; arg 2; rw [liftOk q.written]
  conv => lhs; whnf; arg 2; rw [liftOk done]
  conv => lhs; whnf; arg 3; tactic =>
    apply (fun (b : Bool) (h : ¬b=true) => (Subsingleton.elim _ _ : instDecidableEqBool b true=.isFalse h))
    simp
  conv => lhs; whnf; arg 2; rw [liftOk (mapOk valid _)]
  conv => lhs; whnf; arg 2; rw [liftOk (mapOk target _)]
  conv => lhs; whnf; arg 2; rw [liftOk rp]
  conv => lhs; whnf; arg 2; rw [liftOk run]
  conv => lhs; whnf; arg 3; tactic =>
    apply (fun (b : Bool) (h : b=true) => (Subsingleton.elim _ _ : instDecidableEqBool b true=.isTrue h))
    simp
  conv => lhs; whnf; arg 2; simp [List.forIn_cons,n1,n2,s1,s2,IO.ofExcept,ioLeft]
  conv => lhs; whnf; arg 2; rw [liftOk rel]
  change EST.bind (commitPrepared (args arg dest name) opts ⟨name⟩ src (emit src q.ws,none)) _ w' = _
  cases h : commitPrepared (args arg dest name) opts ⟨name⟩ src (emit src q.ws,none) w' <;> simp only [EST.bind,h] <;> rfl
end PrefixAdd
