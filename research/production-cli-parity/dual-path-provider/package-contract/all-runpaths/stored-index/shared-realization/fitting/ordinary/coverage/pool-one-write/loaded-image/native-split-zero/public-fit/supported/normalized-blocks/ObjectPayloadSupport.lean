import SectionSupport
import Patchelf.Elf.ClassObjects
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded
namespace VersionSupport

def pieces (layers : List LoadPages) (s : Span) :=
  let stop := s.pos+s.len
  let cuts := (s.pos :: stop :: layers.flatMap (fun p =>
    [p.fileVA.pos,p.fileVA.pos+p.fileVA.len,p.zeroVA.pos,p.zeroVA.pos+p.zeroVA.len])).filter
    (fun x => s.pos ≤ x && x ≤ stop) |>.mergeSort
  cuts.zip (cuts.drop 1)

def cell (size : Nat) (layers : List LoadPages) (ab : Nat × Nat) : Option Span := do
  let .file off := initialByte layers ab.1 | none
  let len := min (ab.2-ab.1) (size-off)
  if len == 0 then none else some ⟨off,len⟩

def PayloadFrame (src : ByteArray) (ws : Words) (_v : View) (layers : List LoadPages) (area : Span) : Prop :=
  ∀ x ∈ (pieces layers area).filterMap (cell src.size layers), physical src ws x

private theorem segment (h : PayloadFrame src ws v ls area) (hab : (a,b) ∈ pieces ls area)
    (hf : initialByte ls a = .file off) (hi : j ≤ min (b-a) (src.size-off)) :
    (emit src ws).extract (off+i) (off+j) = src.extract (off+i) (off+j) := by
  let n := min (b-a) (src.size-off)
  by_cases empty : n = 0
  · have z : j = 0 := by omega
    subst j
    simp only [Nat.add_zero,ByteArray.extract_add_left]
  have hx : (⟨off,n⟩ : Span) ∈ (pieces ls area).filterMap (cell src.size ls) :=
    List.mem_filterMap.mpr ⟨(a,b),hab,by simp [cell,hf,n,show min (b-a) (src.size-off) ≠ 0 from empty]⟩
  have eq := congrArg (fun bs : ByteArray => bs.extract i j) (emit_read (s := ⟨off,n⟩) (h _ hx) (by simp))
  change ((emit src ws).extract off (off+n)).extract i j = (src.extract off (off+n)).extract i j at eq
  simpa only [ByteArray.extract_extract,Nat.min_eq_left (show off+j ≤ off+n by omega)] using eq

theorem objectPayload_eq (h : PayloadFrame src ws v layers area) :
    objectPayload v (emit src ws) layers area = objectPayload v src layers area := by
  unfold objectPayload
  simp only [emit_size]
  apply congrArg (Bind.bind (need _ _))
  funext u
  cases hp : layers.reverse.find? (fun p => p.fileVA.overlaps area || p.zeroVA.overlaps area)
  case' some page =>
    apply ite_congr rfl (fun _ => rfl)
    intro _
  all_goals
    apply congrArg (fun m : Except String (Std.ExtHashMap Nat ByteArray) => m >>= fun r => pure (area.len,r))
    apply List.forIn'_congr (as := pieces layers area) rfl rfl
    intro p member acc
    rcases p with ⟨a,b⟩
    dsimp only
    apply ite_congr rfl (fun _ => rfl)
    intro _
    cases hs : initialByte layers a with
    | missing => rfl
    | zero => rfl
    | file off =>
      apply congrArg (Bind.bind (need _ _))
      funext _
      apply congrArg (fun m : Except String (Std.ExtHashMap Nat ByteArray) => m >>= fun r => pure (ForInStep.yield r))
      apply congrArg (forIn _ acc)
      funext k m
      dsimp only
      rw [segment (i := max (a-area.pos) (k*4096)-(a-area.pos))
        (j := min (a-area.pos+min (b-a) (src.size-off)) (k*4096+4096)-(a-area.pos)) h member hs (by omega)]

theorem objectValues_eq (objects : List ObjectLocation)
    (files : ∀ obj ∈ objects, ∀ area, obj.file = some area → physical src ws area)
    (memory : ∀ obj ∈ objects, PayloadFrame src ws v layers obj.memory) :
    objectValues v (emit src ws) layers objects = objectValues v src layers objects := by
  unfold objectValues
  apply mappedEq
  intro obj member
  have fileEq : obj.file.map (fun a => a.bytes (emit src ws)) = obj.file.map (fun a => a.bytes src) := by
    cases hf : obj.file with
    | none => rfl
    | some area =>
      simp only [Option.map_some]
      exact congrArg some (emit_read (files obj member area hf) (by simp))
  simp only [fileEq,objectPayload_eq (memory obj member)]
end VersionSupport
#print axioms VersionSupport.objectPayload_eq
#print axioms VersionSupport.objectValues_eq
