import VersionUseCount
open Patchelf.Elf ClassView StoredNeeded DirectRelocations
namespace FixedOrigin.Version

private def roleWindow (src : ByteArray) (q : Output dst) (v w : View) (a b : PathNameRole)
    (p : Nat × Nat) : Except String (PLift (∀ va n,
      coord a.rows p.1 = .ok (some va) → required a.rows p.2 = .ok n → n ≠ 0 →
      v.runtimeBytes (some a.layers) src va n = w.runtimeBytes (some b.layers) dst va n)) := do
  let ⟨opt,chosen⟩ ← marked (coord a.rows p.1)
  match opt with
  | none => return ⟨by intro va _ hv; simp [chosen] at hv⟩
  | some va =>
    let ⟨n,length⟩ ← marked (required a.rows p.2)
    if z : n=0 then return ⟨by intro _ _ _ eq ne; exact False.elim (ne ((Except.ok.inj (eq.symm.trans length)).trans z))⟩
    let ⟨_,left,right⟩ ← q.common src v w a b va n
    return ⟨by
      intro va' n' hva hn _
      obtain rfl := Option.some.inj (Except.ok.inj (chosen.symm.trans hva))
      obtain rfl := Except.ok.inj (length.symm.trans hn)
      exact left.trans right.symm⟩

def fromCounts (src : ByteArray) (q : Output dst) (v w : View) (a b : PathNameRole)
    (fmt : v.format=w.format) : Except String (PLift (∀ c d,
      v.runtimeNameCounts64 src a.layers a.rows = .ok c →
      w.runtimeNameCounts64 dst b.layers b.rows = .ok d → c.uses = d.uses)) := do
  let ⟨coordinates⟩ ← ensure ((tags.all fun k => a.rows.filter (·.1==k) == b.rows.filter (·.1==k))=true)
    "changed selector of version use"
  let ⟨collect⟩ ← ensure (a.rows.any (·.1 == 0x6ffffff0) = b.rows.any (·.1 == 0x6ffffff0))
    "changed presence of VERSYM"
  let ⟨windows⟩ ← VersionSupport.allFacts (roleWindow src q v w a b) roles
  have eq := GrowingVersionUses.observe_eq v w src dst (some a.layers) (some b.layers) fmt a.rows b.rows
    (usesObserver (a.rows.any (·.1 == 0x6ffffff0))) (fun k h => by
      unfold coord; rw [eq_of_beq (List.all_eq_true.mp coordinates k h)]) (fun va n h => by
      obtain ⟨p,hp,addr,len,nonempty⟩ := h; exact windows p hp va n addr len nonempty)
  return ⟨by
    intro c d old new
    obtain ⟨left,before,h⟩ := count_rows _ _ _ _ old
    obtain ⟨right,after,g⟩ := count_rows _ _ _ _ new
    rw [←collect] at after
    exact h.trans ((congrArg flattened (Except.ok.inj (before.symm.trans (eq.trans after)))).trans g.symm)⟩
end FixedOrigin.Version
#print axioms FixedOrigin.Version.fromCounts
