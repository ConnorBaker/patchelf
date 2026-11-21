import ObjectFields
import ObjectBytes
import Worlds
open Patchelf Elf ClassView Fields Columns
namespace Fields.Objects

abbrev World := Nat × List LoadPages × List Nat
def moved (p : PlacementImage) (o : ObjectLocation) : ObjectLocation :=
  {o with file := o.file.map (Surfaced p)}
def shortZero (layers : List LoadPages) (s : Span) :=
  match layers.reverse.find? (fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s) with
  | none => false
  | some pg => pg.readable && pg.zeroVA.pos ≤ s.pos && s.pos+s.len ≤ pg.zeroVA.pos+pg.zeroVA.len

theorem payload_shortcut (v : View) (src : ByteArray) (layers : List LoadPages) (s : Span) :
    objectPayload v src layers s =
      if shortZero layers s then pure (s.len,none) else do
        let bytes ← v.runtimeBytes (some layers) src s.pos s.len
        return (s.len,if bytes.data.all (· == 0) then none else some bytes) := by
  cases h : layers.reverse.find? (fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s) <;>
    simp [objectPayload,shortZero,h]

def Filed (src : ByteArray) (p : PlacementImage) (m : Move) (es : List Assignment) (s : Span) :=
  Window p m es s ∧ s.pos+s.len ≤ src.size ∧ s.bytes src=s.bytes p.staged

def Memory (src : ByteArray) (p : PlacementImage) (m : Move) (es : List Assignment)
    (l r : List LoadPages) (s : Span) : Prop :=
  if shortZero l s && shortZero r s then True else
    shortZero l s=false ∧ shortZero r s=false ∧
    match pageOrigin l s with
    | none => False
    | some pos => let q := Span.mk pos s.len
                  Filed src p m es q ∧ pageOrigin r s=some (Surfaced p q).pos

private theorem backed (v : View) (src : ByteArray) (layers : List LoadPages) (s file : Span)
    (origin : pageOrigin layers s=some file.pos) (len : file.len=s.len) (bound : file.pos+s.len≤src.size) :
    v.runtimeBytes (some layers) src s.pos s.len=.ok (file.bytes src) := by
  have got : v.runtimeOrigin (some layers) src s.pos s.len=.ok file := by
    cases s; cases file; simp_all [View.runtimeOrigin,need,pure,Except.pure,bind,Except.bind]
  simp [View.runtimeBytes,got,pure,Except.pure]

theorem payload (v w : View) (src : ByteArray) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (em : p.emit=.ok out) (l r : List LoadPages) (s : Span)
    (resource : Memory src p m es l r s) :
    objectPayload v src l s=objectPayload w out r s := by
  rw [payload_shortcut,payload_shortcut]
  unfold Memory at resource
  split at resource
  · rename_i yes
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
    rw [if_pos a,if_pos b]
  · obtain ⟨old,new,h⟩ := resource
    rw [old,new]; simp only [Bool.false_eq_true,if_false]
    cases origin : pageOrigin l s with
    | none => simp [origin] at h
    | some pos =>
      simp only [origin] at h
      let q : Span := ⟨pos,s.len⟩
      obtain ⟨⟨wf,bound,bytes⟩,no⟩ := h
      have atOld := backed v src l s q origin rfl bound
      obtain ⟨z,hz,size,_⟩ := image p m es hp
      rw [em] at hz; cases hz
      have room : (Surfaced p q).pos+s.len ≤ out.size := by
        have a := wf.1; have b := wf.2.1
        change q.pos+q.len ≤ p.staged.size at a
        change _+q.len ≤ _; rw [size]; unfold Surfaced physical; dsimp; split <;> omega
      have atNew := backed w out r s (Surfaced p q) no rfl room
      rw [atOld,atNew,window p m es hp em q wf,bytes]

private theorem mapEq {f h : α → Except String β} (xs : List α) (agree : ∀ x∈xs, f x=h x) :
    xs.mapM f=xs.mapM h := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.mapM_cons,agree x (by simp),ih (fun y hy => agree y (by simp [hy]))]

theorem values (v w : View) (src : ByteArray) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (em : p.emit=.ok out) (l r : List LoadPages) (os : List ObjectLocation)
    (phys : ∀ o∈os, ∀ q, o.file=some q → Filed src p m es q)
    (mem : ∀ o∈os, Memory src p m es l r o.memory) :
    objectValues v src l os=objectValues w out r (os.map (moved p)) := by
  unfold objectValues
  rw [List.mapM_map]
  apply mapEq
  intro o ho
  have file : o.file.map (·.bytes src) = (moved p o).file.map (·.bytes out) := by
    cases eq : o.file with
    | none => simp [moved,eq]
    | some q =>
      obtain ⟨wf,_,bytes⟩ := phys o ho q eq
      simp [moved,eq,window p m es hp em q wf,bytes]
  dsimp only [Function.comp_apply]
  rw [file,payload v w src p m es hp em l r o.memory (mem o ho)]
  rfl

end Fields.Objects
