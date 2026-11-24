import Recorded
import Std.WP.Monad.Instances
namespace RecordedLibrary
/-- The recorded caller observes only the state interpretation. The counter is deliberately outside it. -/
structure Model (α : Type) where
  effect : StateM Nat α
  count : Nat
instance : Monad Model where
  pure x := ⟨pure x, 1⟩
  bind a f := ⟨a.effect >>= fun x => (f x).effect, a.count+1⟩
instance : MonadLiftT Model (StateM Nat) where monadLift := Model.effect
instance : LawfulMonadLiftT Model (StateM Nat) where
  monadLift_pure _ := rfl
  monadLift_bind _ _ := rfl

theorem noLawfulModel : ¬ LawfulMonad Model := by
  intro h
  have wrong := congrArg Model.count (h.pure_bind () (fun _ => (pure () : Model Unit)))
  contradiction

def alternating (_ : ByteArray) : Model Bool := ⟨(fun i => (i == 1,i+1)),0⟩

def check : IO Unit := do
  let path := "/a:/b:/c".toUTF8; let deps := ["p".toUTF8,"p".toUTF8]
  let (target,s,calls) := Recorded.answerM alternating 0 path deps []
  let before := "/a/p".toUTF8; let middle := "/b/p".toUTF8; let after := "/c/p".toUTF8
  unless target == "/a".toUTF8 && s == 4 && calls == [(before,false),(before,true),(middle,false),(after,false)] do
    throw (IO.userError "variable duplicate classifications")
  let stateful : ByteArray → StateM Nat Bool := fun _ i => (true,i+1)
  let (early,visits,short) := Recorded.answerM stateful 0 path deps []
  unless early == "/a".toUTF8 && visits == 2 && short == [(before,true),(before,true)] do
    throw (IO.userError "resolved duplicate still probed")
  let (plain,hits) := Recorded.answer (fun _ => false) path deps []
  unless plain.isEmpty && hits.length == 6 do throw (IO.userError "Id total miss")
  let opened ← IO.mkRef (#[] : Array ByteArray)
  let probe := fun (p : ByteArray) => do
    opened.modify (·.push p)
    if (← opened.get).size == 2 then throw (IO.userError "second open stopped")
    pure false
  let stopped ← try
    let _ ← Editor.SearchPath.shrink probe path deps []
    pure false
  catch e => pure (e.toString == "second open stopped")
  unless stopped && (← opened.get) == #[before,before] do throw (IO.userError "continued after fatal probe")
  IO.println "second physical IO callback threw; exactly two callbacks ran"
  IO.println "ignored tag admits lawful state projection while violating left identity; alternating 4 calls, resolved 2, stationary miss 6"
#eval check
#check Recorded.selectedM (m := Model) (σ := Nat)
#print axioms noLawfulModel
end RecordedLibrary
