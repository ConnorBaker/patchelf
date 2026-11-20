import ImportResource
namespace VersionSupport
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded PathVersionNeeds

abbrev defRoots (r : PathNameRole) := r.rows.filter (·.1 == 0x6ffffffc)

structure DefinitionFrame (src : ByteArray) (ws : Words) (v : View) (r : PathNameRole) (start : Nat) : Prop where
  reaches : ∃ domain : List Nat, start ∈ domain ∧ ∀ va ∈ domain,
    VirtualFrame src ws v r.layers va 20 ∧ ∃ raw, v.runtimeBytes (some r.layers) src va 20 = .ok raw ∧
    (v.format.read raw 16 4 ≠ 0 → va+v.format.read raw 16 4 ∈ domain)

private theorem traversal (xs : List α) (before after : α → σ → Except String (ForInStep σ))
    (P : σ → Prop) (init : σ) (start : P init)
    (step : ∀ x s, P s → after x s = before x s)
    (next : ∀ x s t, P s → before x s = .ok (.yield t) → P t) :
    forIn xs init after = forIn xs init before := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons,step x init start]
    cases h : before x init with
    | error => rfl
    | ok f => cases f with
      | done => rfl
      | yield t => exact ih t (next x init t start h)

private abbrev Acc := MProd (Option (List Nat)) (MProd (List Nat) Nat)

theorem definitions_reopened (a b : PathNameRole) (h : defRoots a = #[] ∨
    ∃ tag start, defRoots a = #[(tag,start)] ∧ DefinitionFrame src ws v a start)
    (ls : b.layers = a.layers) (tags : defRoots b = defRoots a) :
    localIndices (emit src ws) v b = localIndices src v a := by
  rcases h with h | ⟨tag,start,h,⟨domain,first,closed⟩⟩
  · rw [local_absent _ _ _ (tags.trans h),local_absent _ _ _ h]
  delta localIndices
  rw [show b.rows.filter (·.1 == 0x6ffffffc) = #[(tag,start)] from tags.trans h,
      show a.rows.filter (·.1 == 0x6ffffffc) = #[(tag,start)] from h,ls,emit_size]
  change ((forIn [:src.size/20+1] (⟨none,[],start⟩ : Acc) _ : Except String Acc) >>= _) =
    ((forIn [:src.size/20+1] (⟨none,[],start⟩ : Acc) _ : Except String Acc) >>= _)
  congr 1
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  apply traversal (P := fun state => state.snd.snd ∈ domain)
  · exact first
  · intro i state hit
    dsimp only
    rw [virtual_eq (closed _ hit).1]
  · intro i state next hit yield
    obtain ⟨_,raw,read,advance⟩ := closed _ hit
    rw [read] at yield
    by_cases addr : state.snd.snd % 4 = 0 ∧ state.snd.snd+20 ≤ 256^v.format.word
    all_goals by_cases revision : v.format.read raw 0 2 = 1
    all_goals by_cases base : v.format.read raw 2 2 % 2 = 0
    all_goals by_cases term : v.format.read raw 16 4 = 0
    all_goals by_cases stride : 20 ≤ v.format.read raw 16 4 ∧ v.format.read raw 16 4 % 4 = 0
    all_goals simp [need,bind,Except.bind,pure,Except.pure,addr,revision,base,term,stride] at yield
    all_goals subst next; exact advance term
