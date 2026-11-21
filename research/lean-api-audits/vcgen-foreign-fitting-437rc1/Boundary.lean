import Fitting
open StoredNeeded (Observation)
noncomputable section
def factored (src : ByteArray) (pairs : List StoredNeeded.Names) (page : Nat)
    (fallback : MappedRequirements.Source → Observation → Except String ByteArray) : Except String ByteArray := do
  let source ← MappedRequirements.elect src
  let stored := do
    let bytes ← foreignStored src pairs
    retainForeignOperands src bytes
    finishWith src bytes source pairs
  match stored with
  | .ok bytes => return bytes
  | .error reason =>
    let some role := source | throw reason
    let _ ← (StoredNeeded.noRuntimeCache src.size).run src
    let original ← StoredNeeded.interpret src
    let wanted := (original.1.map (StoredNeeded.action pairs),original.2)
    let fitting := _root_.fitting src pairs page role source reason wanted
    match fitting with
    | .ok out => return out
    | .error why => (fallback role original).mapError fun _ => why

theorem sameForeign (src pairs page fallback) :
    foreignWith src pairs page fallback = factored src pairs page fallback := rfl

/-- All normal and error results of the common suffix in their operational order. -/
def tailResult (src : ByteArray) (pairs : List StoredNeeded.Names) (source : Option MappedRequirements.Source)
    (wanted : Observation) (b : ByteArray) : Except String ByteArray :=
  match checkObservation true wanted b with
  | .error e => .error e
  | .ok () => match finishWith src b source pairs with
    | .error e => .error e
    | .ok v => match retainForeignOperands src v with
      | .error e => .error e
      | .ok () => .ok v

theorem firstResult (src pairs page role source reason wanted) :
    fitting src pairs page role source reason wanted =
    match effectivePairs pairs role.dependencies with
    | [] => tailResult src pairs source wanted src
    | [(old,name)] => match ClassView.replaceSlot src name false page (some old) with
      | .ok b => tailResult src pairs source wanted b
      | .error e => .error e
    | _ => .error reason := by
  have tail (b : ByteArray) : (do
      checkObservation true wanted b
      let v ← finishWith src b source pairs
      retainForeignOperands src v
      pure v) = tailResult src pairs source wanted b := by
    cases h : checkObservation true wanted b with
    | error _ => simp [tailResult,h,Bind.bind,Except.bind]
    | ok _ =>
      cases g : finishWith src b source pairs with
      | error _ => simp [tailResult,h,g,Bind.bind,Except.bind]
      | ok v =>
        cases j : retainForeignOperands src v <;> simp [tailResult,h,g,j,Bind.bind,Except.bind,Pure.pure,Except.pure]
  unfold fitting
  generalize effectivePairs pairs role.dependencies = choices
  cases choices with
  | nil => exact tail src
  | cons a t =>
    cases t with
    | cons => rfl
    | nil =>
      obtain ⟨old,name⟩ := a
      dsimp only
      cases h : ClassView.replaceSlot src name false page (some old) with
      | ok b => exact tail b
      | error => rfl
