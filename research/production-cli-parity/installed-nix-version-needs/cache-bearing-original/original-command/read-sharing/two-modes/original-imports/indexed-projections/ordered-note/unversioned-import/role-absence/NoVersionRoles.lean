import NoVersym
open Patchelf.Elf ClassView
namespace AbsentVersym
def Good (r : PathNameRole) : Prop :=
  (has r.rows = false → r.uses = #[]) ∧ ∀ x ∈ r.strings, pathStringTag x.1 = true
def All (s : PathNameSource) : Prop := ∀ w ∈ s.worlds, ∀ r ∈ w.2, Good r

theorem strings (pool : ByteArray) (rows : Array (Nat × Nat)) :
    Holds (pathRoleStrings pool rows) (fun refs => ∀ x ∈ refs, pathStringTag x.1 = true) := by
  unfold pathRoleStrings
  simp only [bind_pure,← Array.forIn_toList]
  apply invLoop
  · intro x acc old
    obtain ⟨t,i⟩ := x
    by_cases string : pathStringTag t = true
    · simp only [string,↓reduceIte]
      apply bindRight; intro ignored
      apply pureH; intro y hy
      rcases Array.mem_push.mp hy with first | rfl
      · exact old _ first
      · exact string
    · simp only [string]
      exact pureH old
  · simp

set_option maxHeartbeats 800000 in
theorem elected (src : ByteArray) : Holds (pathNameSource src) (fun result => ∀ s, result=some s → All s) := by
  unfold pathNameSource
  cases hf : identify (src.extract 0 16) with
  | error why => exact pureH (by simp)
  | ok f =>
    simp only [pure_bind]
    split
    · exact pureH (by simp)
    · apply bindRight; intro v
      apply bindRight; intro secs
      split
      · apply bindRight; intro worlds
        apply bindGot; intro roles hr
        apply pureH; intro s hs; cases hs
        apply invLoop worlds _ (fun ws => ∀ w ∈ ws, ∀ r ∈ w.2, Good r) _ (by simp) _ hr
        intro w ws old
        obtain ⟨pg,ls,origins⟩ := w
        apply bindGot; intro rs h
        apply pureH
        simp only [List.mem_append,List.mem_singleton]
        intro world hw
        rcases hw with first | rfl
        · exact old _ first
        · apply invLoop origins _ (fun zs => ∀ r ∈ zs, Good r) _ (by simp) _ h
          intro o zs earlier
          refine bindRight (v.mappedDynamic src ls o) _ ?_;  rintro ⟨va,rows⟩
          dsimp only
          cases hx : (v.dynamicExtents src o)[0]? with
          | none => exact fun y eq => nomatch eq
          | some extent =>
            refine bindRight (v.mappedPool src ls rows) _ ?_;  rintro ⟨_,pool⟩
            have finish (decl : DeclaredSymbolNames) (uses : Array (Nat × Nat × Nat))
                (keep : has rows = false → uses = #[]) :
                ∀ refs, pathRoleStrings pool rows = .ok refs →
                  ∀ r ∈ zs ++ [⟨⟨va,extent.len⟩,o,ls,rows,pool,decl,refs,uses⟩], Good r := by
              intro refs read r hr
              rcases List.mem_append.mp hr with first | last
              · exact earlier r first
              · obtain rfl := List.mem_singleton.mp last
                exact ⟨keep,strings pool rows refs read⟩
            apply ifH
            · apply bindRight; intro addr
              refine bindGot (v.runtimeNameCounts64 src ls rows) _ ?_
              intro c hc
              have keep : has rows = false → c.uses = #[] := fun a => counts v src ls rows a c hc
              apply ifH
              · apply bindRight; intro stride; apply bindRight; intro ok
                apply bindRight; intro first; apply bindRight; intro second
                refine bindGot _ _ ?_; intro refs got
                exact pureH (finish second c.uses keep refs got)
              · apply bindRight; intro first; apply bindRight; intro second
                refine bindGot _ _ ?_; intro refs got
                exact pureH (finish second c.uses keep refs got)
            · refine bindGot _ _ ?_; intro refs got
              exact pureH (finish #[] #[] (fun _ => rfl) refs got)
      · exact pureH (by intro _ h; cases h; simp [All])
