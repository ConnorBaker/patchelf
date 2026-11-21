import Patchelf.Elf.SourceInsertion.Preparation
open Patchelf Elf ClassView StoredNeeded Research Research.Growth Research.ClassWrites
open PoolAppend
namespace PrefixFamily
set_option linter.unnecessarySimpa false

def Apart (s t : Span) : Prop := s.pos+s.len≤t.pos ∨ t.pos+t.len≤s.pos
instance (s t : Span) : Decidable (Apart s t) := by unfold Apart; infer_instance

private theorem miss (a b : Span) (bytes : ByteArray) (len : bytes.size=a.len)
    (away : Apart a b) {j : Nat} (hj : j<b.len) :
    (if a.pos≤b.pos+j then bytes[b.pos+j-a.pos]? else none)=none := by
  split
  · rw [getElem?_neg]; unfold Apart at away; omega
  · rfl

private theorem assigned_at (ws : Words) (shape : ∀w∈ws, w.2.size=w.1.len)
    (apart : ws.Pairwise (fun a b => Apart a.1 b.1))
    (w : Span × ByteArray) (hw : w∈ws) (j : Fin w.2.size) :
    assigned ws (w.1.pos+j) = some w.2[j.val] := by
  induction ws with
  | nil => simp at hw
  | cons a ws ih =>
    obtain ⟨ahead,rest⟩ := List.pairwise_cons.mp apart
    simp only [List.mem_cons] at hw
    rcases hw with rfl | inside
    · simp [assigned]
    · have aw := ahead w inside
      have arr := shape a (by simp)
      have wr := shape w (by simp [inside])
      have h := miss _ _ _ arr aw (show j.val<w.1.len by simpa [←wr] using j.isLt)
      rcases a with ⟨span,bytes⟩
      simp only [assigned,List.findSome?_cons,h] at *
      exact ih (fun x hx => shape x (by simp [hx])) rest inside

theorem licensed (ws : Words) (src : ByteArray) (read : Span)
    (shape : ∀w∈ws,w.2.size=w.1.len)
    (bounds : ∀ s∈ws.map Prod.fst,s.pos+s.len≤src.size)
    (clear : (ws.map Prod.fst).Pairwise Apart)
    (safe : ∀s∈ws.map Prod.fst,Apart s read) (fits : read.pos+read.len≤src.size) :
    Licensed src ws [read] := by
  constructor
  · intro w hw
    exact ⟨bounds w.1 (List.mem_map_of_mem hw), (shape w hw).symm,
      assigned_at ws shape (List.pairwise_map.mp clear) w hw⟩
  · intro s hs
    obtain rfl := List.mem_singleton.mp hs
    refine ⟨fits,?_⟩
    intro w hw j lo hi
    have sep := safe w.1 (List.mem_map_of_mem hw)
    have eq := shape w hw
    have := j.isLt
    unfold Apart at sep; omega

private theorem scheduleShape (f : Format) (cut d : Nat) (xs : List Origin) :
    ∀w∈schedule f cut d xs,w.2.size=w.1.len := by
  intro w hw
  simp only [schedule,List.mem_reverse,List.mem_filterMap] at hw
  obtain ⟨x,_,h⟩ := hw
  split at h
  · cases h; simp [assignment,writtenBytes,ByteArray.size,Array.size_ofFn]
  · contradiction

theorem allShape (o : Source src text) (d : Nat) : ∀w∈o.words d,w.2.size=w.1.len := by
  intro w hw
  simp only [Source.words,moveWords,roomWords,List.mem_append] at hw
  rcases hw with (a|b)|(a|b)|c <;> apply scheduleShape _ _ _ _ w <;> assumption
end PrefixFamily
