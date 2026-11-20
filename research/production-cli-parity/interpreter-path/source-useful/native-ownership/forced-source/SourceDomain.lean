import Retained
namespace Patchelf.Research.TinyInterpreter
open Elf CLI

structure Domain (src : ByteArray) : Prop where
  sourceParse : parse src = .ok parsed
  size : src.size = 512
  body : (FileTrailer.split src original).body = src
  holes : ((FileTrailer.split src original).holes.filter (FileTrailer.hasData src)).isEmpty = true
  retainedOctet : (src.toByteSlice 291 292).toByteArray = ⟨#[0]⟩
  owners : interpreterProgramReads src original newPath = #[watched src]
  conflicting : (watched src).conflicts 288 (newPath.push 0) = true

theorem force (src : ByteArray) (h : Domain src) :
    interpreterMove src original newPath = some #[false,true,false] := by
  have role : original.interpIdx = some 1 := by decide +kernel
  have sec : original.sections[1]? = some original.sections[1] := by rfl
  simp only [interpreterMove,role,sec,Bind.bind,Option.bind,h.owners]
  change (if (#[watched src].any (fun r => r.conflicts 288 (newPath.push 0))) = true then _ else _) = _
  have any : (#[watched src].any (fun r => r.conflicts 288 (newPath.push 0))) = true :=
    Array.any_eq_true'.mpr ⟨watched src,by simp,h.conflicting⟩
  rw [if_pos any]
  rfl

private theorem restoreNoHoles (src target : ByteArray) (e : ElfFile) (parts : FileTrailer.Input)
    (body : parts.body = src) (holes : (parts.holes.filter (FileTrailer.hasData src)).isEmpty = true)
    (size : target.size ≠ src.size) : FileTrailer.restore src e parts target = .ok target := by
  have different : (target == src) = false := by
    cases eq : (target == src) with
    | false => rfl
    | true =>
      have same : target.data = src.data := beq_iff_eq.mp eq
      exact (size (congrArg Array.size same)).elim
  simp [FileTrailer.restore,body,holes,different,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem trailer (src : ByteArray) (h : Domain src) :
    FileTrailer.restore src original (FileTrailer.split src original) output = .ok output :=
  restoreNoHoles _ _ _ _ h.body h.holes (by rw [total,h.size]; decide)

#print axioms force
#print axioms trailer
end Patchelf.Research.TinyInterpreter
