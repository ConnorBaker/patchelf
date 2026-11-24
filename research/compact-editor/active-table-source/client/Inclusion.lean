import LengthPlacement
open Editor Header Dynamic FileReading LengthPlacement

/-- Every admissible bounded original placement is accepted with the same coordinates and bytes. -/
theorem LengthPlacement.ofExisting (src body : ByteArray) (ps ss : Array Entry) (metadata : List Area)
    (support : MemorySupport) (spans : List Area) (pos va : Nat) (ws : Writes)
    (bounds : ∀ a ∈ spans, a.stop ≤ src.size)
    (chosen : freshPlace src body ps ss metadata support spans 4 none (some 4) = .ok (pos,va,ws))
    (perms : preserves src spans ws = true) :
    ∃ p, resource src body.size ps ss metadata support spans = some p ∧
      (p.layout.pos,p.layout.va,p.layout.writes src.size body) = (pos,va,ws) := by
  cases g : freshLayout src body.size ps ss metadata support spans 4 none (some 4) with
  | error e => simp [freshPlace,g,bind,Except.bind] at chosen
  | ok l =>
    have eq : (l.pos,l.va,l.writes src.size body) = (pos,va,ws) := Except.ok.inj (by
      simpa only [freshPlace,g,okBind,pure,Except.pure] using chosen)
    have fields : l.writes src.size body = ws := congrArg (fun x : Nat × Nat × Writes => x.2.2) eq
    have fixed : preserves src spans l.fixed = true := by
      rw [←permitted src spans l bounds body,fields,perms]
    have picked : Wheel.acquire (freshLayout src body.size ps ss metadata support spans 4 none (some 4)) = some ⟨l,g⟩ := by
      unfold Wheel.acquire
      rw [witness_ok g]
      rfl
    have legal := And.intro bounds fixed
    unfold resource
    rw [picked]
    simp only [bind,Option.bind,verified,dite_eq_left legal]
    exact ⟨_,rfl,eq⟩
