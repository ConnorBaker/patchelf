import DecodeCore
open Patchelf.Elf ClassView
namespace FixedOrigin.GrowingNames
def Refines (x y : E α) := ∀ a, x=.ok a → y=.ok a
private theorem reflR (x : E α) : Refines x x := fun _ h => h
private theorem bindR (x y : E α) (k l : α → E β) (h : Refines x y)
    (next : ∀ a, Refines (k a) (l a)) : Refines (x >>= k) (y >>= l) := by
  cases e : x with
  | error => exact fun _ eq => nomatch eq
  | ok a => rw [h _ e]; exact next a
private theorem loopR (xs : List α) (a : σ) (f g : α → σ → E (ForInStep σ))
    (each : ∀ x s, Refines (f x s) (g x s)) : Refines (forIn xs a f) (forIn xs a g) := by
  induction xs generalizing a with
  | nil => exact reflR _
  | cons h t ih =>
    simp only [List.forIn_cons]
    apply bindR _ _ _ _ (each _ _)
    intro s; cases s with | yield v => exact ih v | done v => exact reflR _
attribute [local irreducible] Refines
set_option maxHeartbeats 500000 in
theorem refine_core (u v : Format → ByteArray → ByteArray → E (Array (Option ByteArray)))
    (hf : ∀ f p q, Refines (u f p q) (v f p q)) (view f size read) :
    Refines (coreWith u view f size read) (coreWith v view f size read) := by
  unfold coreWith
  simp only [←Array.forIn_toList]
  apply bindR
  · apply loopR; intro sec st
    by_cases live : (sec.kind == 11 || sec.kind == 6)=true
    · simp only [live,if_true]
      cases hp : view.sections[sec.link]? with
      | none => exact reflR _
      | some pool =>
        apply bindR _ _ _ _ (reflR _); intro _
        apply bindR _ _ _ _ (reflR _); intro bytes
        by_cases sym : (sec.kind==11)=true
        · simp only [sym,if_true]; apply bindR _ _ _ _ (reflR _); intro tab
          apply bindR _ _ _ _ (hf _ _ _); intro _; exact reflR _
        · simp only [sym]; exact reflR _
    · simp only [live]; exact reflR _
  · intro linked
    split
    · apply bindR _ _ _ _ (reflR _); intro worlds
      apply bindR
      · apply loopR; rintro ⟨pg,os⟩ acc; dsimp only
        apply bindR
        · apply loopR; rintro ⟨ls,o⟩ rs; dsimp only
          apply bindR _ _ _ _ (reflR _); rintro ⟨a,rows⟩; dsimp only
          apply bindR _ _ _ _ (reflR _); intro extent
          cases extent with
          | none => exact reflR _
          | some ext =>
            apply bindR _ _ _ _ (reflR _); rintro ⟨_,pool⟩; dsimp only
            by_cases sym : (rows.any (fun r => r.1==6))=true
            · simp only [sym,if_true]
              apply bindR _ _ _ _ (reflR _); intro addr
              apply bindR _ _ _ _ (reflR _); intro c
              by_cases stride : ([c.sysvDeclared,c.sysvExports,c.gnuExports,some c.rela,some c.jmprel].any (fun n => n.any (·>0)))=true
              all_goals simp only [stride,↓reduceIte,pure_bind]
              all_goals repeat' (apply bindR _ _ _ _ (reflR _); intro x)
              all_goals
                apply bindR
                · apply loopR; intro s d
                  apply bindR _ _ _ _ (reflR _); intro table
                  apply bindR _ _ _ _ (hf _ _ _); intro _; exact reflR _
                · intro first
                  apply bindR
                  · apply loopR; intro count d; cases count with
                    | none => exact reflR _
                    | some n =>
                      apply bindR _ _ _ _ (reflR _); intro table
                      apply bindR _ _ _ _ (hf _ _ _); intro _; exact reflR _
                  · intro _; exact reflR _
            · simp only [sym]; exact reflR _
        · intro _; exact reflR _
      · intro _; exact reflR _
    · exact reflR _
end FixedOrigin.GrowingNames
