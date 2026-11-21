import Compatible
import DomainLaw
open Patchelf.Elf.ClassView LoadedPrototype ObjectBlocks
namespace FastOrigin

private theorem eachOK (xs : List α) (f : α → Except String β) (h : xs.mapM f = .ok ys)
    (x : α) (mem : x ∈ xs) : (f x).isOk := by
  induction xs generalizing ys with
  | nil => simp at mem
  | cons y rest ih =>
    cases first : f y <;> cases tail : rest.mapM f <;>
      simp_all [List.mapM_cons,bind,Except.bind]
    rcases mem with rfl | later
    · rw [first]; rfl
    · exact ih later

theorem eachOKOfPayload (h : objectPayload v src ls s = .ok result) (hi : i < s.len) :
    (LoadedFrame.readByte src ls (s.pos+i)).isOk := by
  have e := payloadSuccess h
  unfold meaning observed at e
  cases all : (List.range s.len).mapM (fun j => LoadedPrototype.atByte src ls (s.pos+j)) with
  | error => simp [all,Except.map] at e
  | ok ys => exact eachOK _ _ all _ (List.mem_range.mpr hi)

theorem retained (h : objectPayload v src ls s = .ok result) (width : s.pos+s.len ≤ 256^v.format.word) :
    ∃ p, traverse v src ls s (blockConsumer s.len) = .ok p ∧
      result = compact (fun i : Fin s.len => (value (s.len,p.val) i).getD 0) := by
  have eligible := (ObjectDomain.onOriginal v src ls s (blockConsumer s.len)).2 ⟨width,by
    intro y lo hi
    have good := eachOKOfPayload h (show y-s.pos < s.len by omega)
    rw [show s.pos+(y-s.pos) = y by omega] at good
    unfold ObjectDomain.Readable
    cases place : initialOffset ls src.size y <;> simpa [LoadedFrame.readByte,place,bind,Except.bind] using good⟩
  cases new : traverse v src ls s (blockConsumer s.len) with
  | error => simp [new,Except.isOk,Except.toBool] at eligible
  | ok p => exact ⟨p,rfl,sparseAgrees h new⟩
end FastOrigin
