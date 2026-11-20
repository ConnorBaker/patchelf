import Apps
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Research.Apps
/-- Every file-backed layer in any admitted world covers both halves or neither:
the watched pair is wholly inside their common 64-KiB-aligned page cell. -/
theorem fixed_cover (p : Slot → Nat) (page : Nat)
    (supported : page∈[4096,8192,16384,32768,65536]) :
    let f := (loadPages page p).fileVA
    (f.overlaps ⟨196657,16⟩ = true ∨ f.overlaps ⟨196673,16⟩ = true) →
      f.pos≤196657 ∧ 196689≤f.pos+f.len := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at supported
  rcases supported with rfl|rfl|rfl|rfl|rfl <;>
    simp only [loadPages,Span.overlaps,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] <;>
    omega
end Patchelf.Research.Apps
namespace Patchelf.Research.Apps
private def Adjacent (a b : Option Nat) : Prop :=
  ∀ x y, a=some x → b=some y → y=x+16

private theorem pageOrigin_adjacent (layers : List LoadPages)
    (cover : ∀ l∈layers,
      (l.fileVA.overlaps ⟨196657,16⟩=true ∨ l.fileVA.overlaps ⟨196673,16⟩=true) →
      l.fileVA.pos≤196657 ∧ 196689≤l.fileVA.pos+l.fileVA.len) :
    Adjacent (pageOrigin layers ⟨196657,16⟩) (pageOrigin layers ⟨196673,16⟩) := by
  suffices all : ∀ rev : List LoadPages,
      (∀ l∈rev.reverse,
        (l.fileVA.overlaps ⟨196657,16⟩=true ∨ l.fileVA.overlaps ⟨196673,16⟩=true) →
        l.fileVA.pos≤196657 ∧ 196689≤l.fileVA.pos+l.fileVA.len) →
      Adjacent (pageOrigin rev.reverse ⟨196657,16⟩) (pageOrigin rev.reverse ⟨196673,16⟩) by
    simpa using all layers.reverse (by simpa using cover)
  intro rev
  induction rev with
  | nil => simp [Adjacent,pageOrigin]
  | cons l tail ih =>
    intro cover
    simp only [List.reverse_cons] at cover ⊢
    let ls := tail.reverse
    have before := ih (fun x hx => cover x (List.mem_append_left _ hx))
    have here := cover l (by simp)
    cases h1 : pageOrigin ls ⟨196657,16⟩ with
    | none =>
      cases h2 : pageOrigin ls ⟨196673,16⟩ with
      | none =>
        simp only [ls,pageOrigin,List.foldl_append,List.foldl_cons,List.foldl_nil] at h1 h2 ⊢
        try simp only [h1,h2]
        intro a b ha hb
        repeat' first | split at ha | split at hb
        all_goals simp_all [Adjacent,Span.overlaps] <;> omega
      | some old2 =>
        simp only [ls,pageOrigin,List.foldl_append,List.foldl_cons,List.foldl_nil] at h1 h2 ⊢
        try simp only [h1,h2]
        intro a b ha hb
        repeat' first | split at ha | split at hb
        all_goals simp_all [Adjacent,Span.overlaps] <;> omega
    | some old1 =>
      cases h2 : pageOrigin ls ⟨196673,16⟩ with
      | none =>
        simp only [ls,pageOrigin,List.foldl_append,List.foldl_cons,List.foldl_nil] at h1 h2 ⊢
        try simp only [h1,h2]
        intro a b ha hb
        repeat' first | split at ha | split at hb
        all_goals simp_all [Adjacent,Span.overlaps] <;> omega
      | some old2 =>
        have related := before old1 old2 h1 h2
        simp only [ls,pageOrigin,List.foldl_append,List.foldl_cons,List.foldl_nil] at h1 h2 ⊢
        try simp only [h1,h2]
        intro a b ha hb
        repeat' first | split at ha | split at hb
        all_goals simp_all [Adjacent,Span.overlaps] <;> omega
end Patchelf.Research.Apps
