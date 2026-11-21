import Patchelf.Elf.ClassCacheNotes
open Patchelf.Elf Patchelf.Elf.ClassView
namespace InterpreterOriginal
abbrev World := Nat × List LoadPages × List Nat

private theorem bytesSelf (a : ByteArray) : (a == a) = true := by
  cases a with | mk arr => exact beq_self_eq_true arr

private theorem mapOk {xs : List α} {f : α → Except String β} {g : α → β}
    (h : ∀ x ∈ xs, f x = .ok (g x)) : xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]; rfl

/-- Every read in the assumptions is on the original file. This covers the
    actual fitting identity and its final kernel, counted and mapped name gate. -/
theorem unchanged (src path : ByteArray) (v : View) (s : Section) (worlds : List World)
    (parsed : view src = .ok v) (named : v.section src ".interp" = .ok s)
    (wire : s.file.bytes src = path.push 0)
    (kernel : v.kernelInterpreter src = .ok (InterpSection.visible path))
    (pages : phtWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .linuxMain = .ok worlds)
    (memory : ∀ (w : World), w ∈ worlds → ∃ origin i, w.2.2 = [origin] ∧
      (Span.mk origin v.pht.len).within src.size = true ∧
      (let entry := fun j => v.format.field src v.format.program (origin+j*v.format.program.size)
       uniqueIndex (Array.range v.segments.size) (fun j => entry j .kind == 3) "mapped interpreter segment" = .ok i ∧
       entry i .address+(InterpSection.visible path).size+1 ≤ 256^v.format.word ∧
       v.runtimeBytes (some w.2.1) src (entry i .address) ((InterpSection.visible path).size+1) =
         .ok ((InterpSection.visible path).push 0))) :
    v.setInterpreter src path = .ok src ∧ checkInterpreterNames src src path = .ok () := by
  have bound := congrArg ByteArray.size wire
  simp only [Span.bytes,ByteArray.size_extract] at bound
  have within : (path.push 0).size ≤ s.file.len := by omega
  have prefixWire := congrArg (fun b : ByteArray => b.extract 0 (path.push 0).size) wire
  dsimp only at prefixWire
  simp only [Span.bytes,ByteArray.extract_extract,Nat.add_zero,
    Nat.min_eq_left (Nat.add_le_add_left within _),ByteArray.extract_zero_size] at prefixWire
  constructor
  · have active : (s.file.bytes src == path.push 0 &&
        (v.kernelInterpreter src).toOption == some (InterpSection.visible path)) = true := by
      rw [wire,kernel]
      exact Bool.and_eq_true_iff.mpr ⟨bytesSelf _,bytesSelf _⟩
    delta View.setInterpreter
    rw [named]
    change (if (s.file.bytes src == path.push 0 && (v.kernelInterpreter src).toOption ==
      some (InterpSection.visible path)) then (pure src : Except String _) else _) = _
    rw [if_pos active]; rfl
  · unfold checkInterpreterNames interpreterWorldValues
    simp only [parsed,named,kernel,pages,Bind.bind,Except.bind,within,decide_true,prefixWire,
      need,Pure.pure,Except.pure]
    rw [mapOk (g := fun w : World => (w.1,()))]
    · simp [bytesSelf]
    · rintro ⟨page,ls,os⟩ hw
      obtain ⟨origin,i,r,b,sel,mem,bytes⟩ := memory _ hw
      dsimp only at r b sel mem bytes
      subst os
      simp [b,sel,mem,bytes,bytesSelf]
#print axioms unchanged
end InterpreterOriginal
