import VirtualRecord
open Patchelf.Elf ClassView StoredNeeded VersionSupport
namespace SourceRuntime
set_option linter.unusedSimpArgs false
variable {v : View}

/-- Equality only on the original body, with the independently read full file. -/
structure Prefix (body full : ByteArray) : Prop where
  size : body.size ≤ full.size
  bytes : ∀ i, i < body.size → body[i]? = full[i]?

theorem Prefix.of_extract (size : body.size ≤ full.size)
    (bytes : body = full.extract 0 body.size) : Prefix body full := by
  refine ⟨size,fun i hi => ?_⟩
  have same := congrArg (fun b : ByteArray => b[i]?) bytes
  have big : i < full.size := Nat.lt_of_lt_of_le hi size
  have small : i < (full.extract 0 body.size).size := by
    simpa only [ByteArray.size_extract,Nat.zero_add,Nat.sub_zero,Nat.min_eq_left size] using hi
  change body[i]? = (full.extract 0 body.size)[i]? at same
  rw [getElem?_pos (full.extract 0 body.size) i small,ByteArray.getElem_extract] at same
  simpa only [getElem?_pos full i big,Nat.zero_add] using same

theorem Prefix.slice (h : Prefix body full) (bound : off+n ≤ body.size) :
    (Span.mk off n).bytes full = (Span.mk off n).bytes body := by
  change full.extract off (off+n) = body.extract off (off+n)
  apply (ByteArray.extract_eq_extract_iff_getElem (by have := h.size; omega) bound).2
  intro i hi
  have inside : off+i < body.size := by omega
  have outside : off+i < full.size := Nat.lt_of_lt_of_le inside h.size
  have same := h.bytes (off+i) inside
  simpa only [getElem?_pos body (off+i) inside,getElem?_pos full (off+i) outside,Option.some.injEq] using same.symm

theorem Prefix.license (h : Prefix body full) (old : Licensed body ws reads) :
    Licensed full ws reads := by
  refine ⟨?_,?_⟩
  · intro w hw
    obtain ⟨bound,len,bytes⟩ := old.1 w hw
    exact ⟨by have := h.size; omega,len,bytes⟩
  · intro s hs
    obtain ⟨bound,bytes⟩ := old.2 s hs
    refine ⟨by have := h.size; omega,?_⟩
    intro w hw j lo hi
    have prior := bytes w hw j lo hi
    have inside : w.1.pos+j.val < body.size := by
      have := (old.1 w hw).1
      have := (old.1 w hw).2.1
      have := j.isLt
      omega
    exact (h.bytes _ inside).symm.trans prior

/-- This uses the actual affine page selector, including its page offset. -/
theorem contiguous (h : Prefix body full)
    (origin : pageOrigin layers ⟨addr,n⟩ = some off) (bound : off+n ≤ body.size) :
    v.runtimeBytes (some layers) full addr n = v.runtimeBytes (some layers) body addr n := by
  have large : off+n ≤ full.size := Nat.le_trans bound h.size
  simp only [View.runtimeBytes,View.runtimeOrigin,origin,need,bound,large,decide_true,
    ite_true,bind,Except.bind,pure,Except.pure]
  exact congrArg Except.ok (h.slice bound)

/-- Actual per-byte physical origins, allowing a former zero-fill byte to
    become a present source byte of value zero. No emitted bytes are read. -/
def ByteAgrees (body full : ByteArray) (layers : List LoadPages) (addr : Nat) : Prop :=
  ∃ a b, initialOffset layers body.size addr = .ok a ∧
    initialOffset layers full.size addr = .ok b ∧
    ((a.bind (body[·]?)).getD 0) = ((b.bind (full[·]?)).getD 0)

theorem fallback (small : v.runtimeOrigin (some layers) body addr n = .error e)
    (large : v.runtimeOrigin (some layers) full addr n = .error f)
    (word : addr+n ≤ 256^v.format.word) (size : n ≤ body.size) (bound : n ≤ full.size)
    (bytes : ∀ i : Fin n, ByteAgrees body full layers (addr+i.val)) :
    v.runtimeBytes (some layers) full addr n = v.runtimeBytes (some layers) body addr n := by
  simp only [View.runtimeBytes,small,large,need,word,size,bound,decide_true,
    Bool.true_and,ite_true,bind,Except.bind,pure,Except.pure]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.div_one]
  congr 1
  apply List.forIn'_congr rfl rfl
  intro i inside acc
  have lt : i < n := by simpa using inside
  obtain ⟨a,b,ha,hb,same⟩ := bytes ⟨i,lt⟩
  simp only [ha,hb,bind,Except.bind,pure,Except.pure,same]

theorem contiguous_frame (h : Prefix body full)
    (origin : pageOrigin layers ⟨addr,n⟩ = some off) (bound : off+n ≤ body.size)
    (old : VirtualFrame body ws v layers addr n) : VirtualFrame full ws v layers addr n := by
  have large : off+n ≤ full.size := Nat.le_trans bound h.size
  simp only [VirtualFrame,View.runtimeOrigin,origin,need,bound,large,decide_true,
    ite_true,bind,Except.bind,pure,Except.pure] at old ⊢
  exact h.license old

/-- A bounded source profile for both execution paths of the existing reader.
    A fallback/fast-path switch is deliberately outside this sufficient profile. -/
inductive Window (body full : ByteArray) (v : View) (layers : List LoadPages) (addr n : Nat) : Prop
  | affine (off : Nat) (origin : pageOrigin layers ⟨addr,n⟩ = some off)
      (bound : off+n ≤ body.size) : Window body full v layers addr n
  | split (e f : String)
      (small : v.runtimeOrigin (some layers) body addr n = .error e)
      (large : v.runtimeOrigin (some layers) full addr n = .error f)
      (word : addr+n ≤ 256^v.format.word) (size : n ≤ body.size) (bound : n ≤ full.size)
      (bytes : ∀ i : Fin n, ByteAgrees body full layers (addr+i.val)) : Window body full v layers addr n

theorem Window.read (h : Prefix body full) (w : Window body full v layers addr n) :
    v.runtimeBytes (some layers) full addr n = v.runtimeBytes (some layers) body addr n := by
  cases w with
  | affine off origin bound => exact contiguous h origin bound
  | split e f small large word size bound bytes => exact fallback small large word size bound bytes
end SourceRuntime
#print axioms SourceRuntime.contiguous
#print axioms SourceRuntime.fallback
#print axioms SourceRuntime.contiguous_frame
