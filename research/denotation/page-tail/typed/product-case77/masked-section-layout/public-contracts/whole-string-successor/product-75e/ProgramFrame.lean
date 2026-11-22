import Patchelf.Elf.PathProgramReads
open Patchelf Elf
namespace ProgramFrame
private theorem choosePure [Pure m] (p : Prop) [Decidable p] (x y : α) :
    (if p then (pure x : m α) else pure y) = pure (if p then x else y) := by split <;> rfl
private theorem chooseYield (p : Prop) [Decidable p] (x y : α) :
    (if p then ForInStep.yield x else .yield y) = .yield (if p then x else y) := by split <;> rfl
private theorem sameFold (xs : Array α) (y : β) (f : α → β → Except String (ForInStep β))
    (keep : ∀ x∈xs, f x y=.ok (.yield y)) : forIn xs y f = pure y := by
  rw [← Array.forIn_toList]
  have h : ∀ x∈xs.toList, f x y=.ok (.yield y) := by simpa using keep
  generalize xs.toList = l at h ⊢
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forIn_cons,h a (by simp)]
    apply ih (fun x hx => h x (by simp [hx]))
attribute [local irreducible] payloadMapping Decode.decodeShdrs ProgramHeader.write
theorem stable (rs : Array PathProgramRead) (dst : ElfFile) (out : ByteArray)
    (keep : ∀ r∈rs, ∃ ph, r.role=.opaque ∧ dst.phdrs[r.index]?=some ph ∧
      (ph.write != r.header.write)=false ∧ r.mapping.get=.mapped ∧
      (payloadMapping dst ph != r.mapping.get)=false ∧ r.bytes.size=r.header.filesz.val ∧
      r.header.offset.val+r.header.filesz.val ≤ out.size ∧
      (out.toByteSlice r.header.offset.val (r.header.offset.val+r.header.filesz.val) != r.bytes)=false) :
    restorePathProgramReadsIn rs dst out = .ok out := by
  cases empty : rs.isEmpty with
  | true => simp [restorePathProgramReadsIn,empty];rfl
  | false =>
    simp only [restorePathProgramReadsIn,empty,Bool.false_eq_true,if_false,pure_bind,choosePure,chooseYield,
      Array.forIn_pure_yield_eq_foldl,Std.Legacy.Range.forIn'_eq_forIn'_range',List.forIn'_pure_yield_eq_foldl]
    rw [sameFold rs]
    · rfl
    · intro r member
      obtain ⟨ph,role,elected,header,usable,mapping,size,within,same⟩ := keep r member
      rw [usable] at mapping
      simp [elected,role,header,usable,mapping,size,Nat.not_lt_of_ge within,same];rfl


/-- Inspect the predicted physical assignment only at the original opaque reads. -/
def compatible (dst : ElfFile) (size : Nat) (window : Nat → Nat → ByteArray) (r : PathProgramRead) : Bool :=
  match r.role, r.mapping.get, dst.phdrs[r.index]? with
  | .opaque, .mapped, some ph =>
    let pos := r.header.offset.val
    let len := r.header.filesz.val
    ph.write == r.header.write && payloadMapping dst ph == .mapped &&
      r.bytes.size == len && pos+len ≤ size && window pos len == r.bytes.toByteArray
  | _,_,_ => false

theorem reflects (rs : Array PathProgramRead) (dst : ElfFile) (out : ByteArray) (size : Nat)
    (window : Nat → Nat → ByteArray) (length : out.size=size)
    (projection : ∀ pos len, window pos len=out.extract pos (pos+len))
    (allowed : rs.all (compatible dst size window)=true) :
    restorePathProgramReadsIn rs dst out=.ok out := by
  apply stable
  intro r hr
  have support : compatible dst size window r=true := by
    obtain ⟨i,hi,eq⟩ := Array.mem_iff_getElem.mp hr
    exact eq ▸ Array.all_eq_true.mp allowed i hi
  unfold compatible at support
  split at support
  next ph role mapped elected =>
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at support
    obtain ⟨⟨⟨⟨row,actual⟩,full⟩,bounds⟩,bytes⟩ := support
    have within : r.header.offset.val+r.header.filesz.val ≤ out.size := length ▸ bounds
    refine ⟨ph,role,elected,?_,mapped,?_,full,within,?_⟩
    · simpa only [bne, Bool.not_eq_false'] using row
    · simpa only [mapped,bne,Bool.not_eq_false'] using actual
    · change (!( (out.toByteSlice _ _).toByteArray == r.bytes.toByteArray))=false
      rw [Bool.not_eq_false']
      rw [projection] at bytes
      simpa [ByteArray.toByteSlice,Nat.le_add_right,within,ByteSlice.toByteArray,
        ByteSlice.start,ByteSlice.stop,ByteSlice.byteArray,ByteSlice.size] using bytes
  next => contradiction
end ProgramFrame
