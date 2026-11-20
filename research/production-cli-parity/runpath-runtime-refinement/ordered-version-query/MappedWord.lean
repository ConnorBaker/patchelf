import PageOrigin
import Patchelf.Elf.MappedVersym
import Init.Data.ByteArray.Lemmas
import Init.Data.Range.Lemmas

namespace Patchelf.Research.MappedWord
open Elf ClassView PageOriginReview

private def fileImage (ls : List LoadPages) (x : Nat) : Option Nat :=
  match initialByte ls x with | .file o => some o | _ => none

private theorem inside_one (s : Span) (x : Nat) :
    s.overlaps ⟨x,1⟩ = true ↔ Inside s x := by
  simp [Span.overlaps,Inside]
  omega

private theorem image (ls : List LoadPages) : Image ls (fileImage ls) := by
  suffices ∀ rev : List LoadPages, Image rev.reverse (fileImage rev.reverse) from by simpa using this ls.reverse
  intro rev
  induction rev with
  | nil => exact .initial _
  | cons l ls ih =>
    rw [List.reverse_cons]
    apply Image.apply ih
    intro x
    unfold Step fileImage
    simp only [initialByte,List.foldl_append,List.foldl_cons,List.foldl_nil,inside_one]
    split
    · trivial
    · split
      · rename_i h
        intro readable
        cases eq : l.hasFile <;> simp [readable,inside_one] <;> rw [if_pos h]
      · rename_i h
        simp [inside_one,h]

private def byteAt (ls : List LoadPages) (bs : ByteArray) (addr : Nat) : Except String UInt8 := do
  let o ← initialOffset ls bs.size addr
  return (o.bind (bs[·]?)).getD 0

def Reads (ls : List LoadPages) (bs : ByteArray) (addr n : Nat) (data : ByteArray) : Prop :=
  data.size = n ∧ ∀ j < n, byteAt ls bs (addr+j) = .ok (data[j]?.getD 0)

private theorem fastReads (o : pageOrigin ls ⟨addr,n⟩ = some pos) (fits : pos+n ≤ bs.size) :
    Reads ls bs addr n (bs.extract pos (pos+n)) := by
  have len : (bs.extract pos (pos+n)).size = n := by
    rw [ByteArray.size_extract]; omega
  refine ⟨len, fun j hj => ?_⟩
  have actual := pageOrigin_sound (w := ⟨addr,n⟩) (image ls) pos o (addr+j)
    (show Inside ⟨addr,n⟩ (addr+j) by unfold Inside; dsimp; omega)
  simp only [fileImage] at actual
  cases h : initialByte ls (addr+j) <;> simp [h] at actual
  rename_i off
  have he : off = pos+j := by omega
  rw [he] at h
  have bound : pos+j < bs.size := by omega
  have idx : j < (bs.extract pos (pos+n)).size := by omega
  simp [byteAt,initialOffset,h,bound,Bind.bind,Except.bind,Pure.pure,Except.pure,
    getElem?_pos (bs.extract pos (pos+n)) j idx,ByteArray.getElem_extract]

private def step (ls : List LoadPages) (bs : ByteArray) (addr i : Nat) (out : ByteArray) :
    Except String (ForInStep ByteArray) := do
  let o ← initialOffset ls bs.size (addr+i)
  return .yield (out.push ((o.bind (bs[·]?)).getD 0))

private theorem pushReads (prev : Reads ls bs addr n acc)
    (h : byteAt ls bs (addr+n) = .ok b) : Reads ls bs addr (n+1) (acc.push b) := by
  obtain ⟨size,prev⟩ := prev
  refine ⟨by simp [ByteArray.size_push,size], fun j hj => ?_⟩
  by_cases earlier : j < n
  · rw [prev j earlier]
    have e : j < acc.size := by omega
    change Except.ok ((acc.data[j]?).getD 0) = Except.ok (((acc.data.push b)[j]?).getD 0)
    simp [Array.getElem?_push,e,Nat.ne_of_lt e]
  · have e : j = n := by omega
    subst j
    rw [h]
    change Except.ok b = Except.ok (((acc.data.push b)[n]?).getD 0)
    change acc.data.size = n at size
    simp only [Array.getElem?_push,size]; rfl

private theorem loopReads (n len : Nat) (prev : Reads ls bs addr n acc)
    (out : forIn (List.range' n len) acc (step ls bs addr) = .ok data) :
    Reads ls bs addr (n+len) data := by
  induction len generalizing n acc with
  | zero => change Except.ok acc = Except.ok data at out; cases Except.ok.inj out; exact prev
  | succ len ih =>
    rw [List.range'_succ,List.forIn_cons] at out
    cases src : initialOffset ls bs.size (addr+n) with
    | error msg => simp [step,src,Bind.bind,Except.bind] at out
    | ok o =>
      simp [step,src,Bind.bind,Except.bind,Pure.pure,Except.pure] at out
      have one : byteAt ls bs (addr+n) = .ok ((o.bind (bs[·]?)).getD 0) := by
        simp [byteAt,src,Bind.bind,Except.bind,Pure.pure,Except.pure]
      simpa [Nat.add_assoc,Nat.add_comm 1 len] using ih _ (pushReads prev one) out

theorem runtime_reads {v : View} (success : v.runtimeBytes (some ls) bs addr n = .ok data) :
    Reads ls bs addr n data := by
  cases orig : v.runtimeOrigin (some ls) bs addr n with
  | ok area =>
    simp [View.runtimeBytes,orig,Pure.pure,Except.pure] at success
    subst data
    cases po : pageOrigin ls ⟨addr,n⟩ with
    | none => simp [View.runtimeOrigin,po,Bind.bind,Except.bind] at orig
    | some pos =>
      by_cases fits : pos+n ≤ bs.size
      · simp [View.runtimeOrigin,po,fits,need,Bind.bind,Except.bind,Pure.pure,Except.pure] at orig
        subst area
        exact fastReads po fits
      · simp [View.runtimeOrigin,po,fits,need,Bind.bind,Except.bind] at orig
  | error why =>
    cases bound : (decide (addr+n ≤ 2^32) && decide (n ≤ bs.size)) with
    | false => simp [View.runtimeBytes,orig,bound,need,Bind.bind,Except.bind] at success
    | true =>
      simp only [View.runtimeBytes,orig,bound,need,if_true,Bind.bind,Except.bind,Pure.pure,Except.pure,
        Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one] at success
      generalize run : forIn (m := Except String) (List.range' 0 n) ByteArray.empty _ = result at success
      cases result <;> simp at success
      subst data
      simpa using loopReads 0 n (show Reads ls bs addr 0 ByteArray.empty by simp [Reads]) run

private theorem read4_congr (f : Format) (left right : ByteArray) (off : Nat)
    (same : ∀ i < 4, left[off+i]?.getD 0 = right[i]?.getD 0) :
    f.read left off 4 = f.read right 0 4 := by
  simp only [Format.read,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.reduceSub,Nat.reduceAdd,Nat.reduceDiv]
  cases f with | mk wide msb =>
    have z := same 0 (by decide); simp only [Nat.add_zero] at z
    cases msb <;> simp [List.range',Format.digit,same,z]

theorem mapped_word {v : View} (f : Format)
    (large : v.runtimeBytes (some ls) bs addr (4*n) = .ok whole)
    (small : v.runtimeBytes (some ls) bs (addr+4*j) 4 = .ok word) (index : j < n) :
    f.read whole (4*j) 4 = f.read word 0 4 := by
  apply read4_congr
  intro i hi
  have hl := (runtime_reads large).2 (4*j+i) (by omega)
  have hs := (runtime_reads small).2 i hi
  rw [Nat.add_assoc] at hs
  exact Except.ok.inj (hl.symm.trans hs)

private theorem loop_ok (n len : Nat) (acc : ByteArray)
    (cells : ∀ i, n ≤ i → i < n+len → ∃ b, byteAt ls bs (addr+i) = .ok b) :
    ∃ data, forIn (List.range' n len) acc (step ls bs addr) = .ok data := by
  induction len generalizing n acc with
  | zero => exact ⟨acc,rfl⟩
  | succ len ih =>
    obtain ⟨b,hb⟩ := cells n (by omega) (by omega)
    cases src : initialOffset ls bs.size (addr+n) with
    | error msg => simp [byteAt,src,Bind.bind,Except.bind] at hb
    | ok o =>
      rw [List.range'_succ,List.forIn_cons]
      simp only [step,src,Bind.bind,Except.bind,Pure.pure,Except.pure]
      exact ih _ _ (fun i lo hi => cells i (by omega) (by omega))

private theorem runtime_ok {v : View}
    (bound : addr+n ≤ 2^32 ∧ n ≤ bs.size)
    (cells : ∀ i < n, ∃ b, byteAt ls bs (addr+i) = .ok b) :
    ∃ data, v.runtimeBytes (some ls) bs addr n = .ok data := by
  cases orig : v.runtimeOrigin (some ls) bs addr n with
  | ok area => exact ⟨area.bytes bs,by simp [View.runtimeBytes,orig,Pure.pure,Except.pure]⟩
  | error why =>
    obtain ⟨data,run⟩ := loop_ok (ls := ls) (bs := bs) (addr := addr) 0 n ByteArray.empty
      (fun i _ hi => cells i (by omega))
    refine ⟨data,?_⟩
    simp only [View.runtimeBytes,orig,decide_eq_true bound.1,decide_eq_true bound.2,need,
      Bool.and_true,if_true,Bind.bind,Except.bind,Pure.pure,Except.pure,
      Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
    generalize r : forIn (m := Except String) (List.range' 0 n) ByteArray.empty _ = result
    have e := r.symm.trans run
    rw [e]

private theorem origin_append (ls : List LoadPages) (l : LoadPages) (w : Span) :
    pageOrigin (ls ++ [l]) w =
    (if l.zeroVA.overlaps w then none else if !l.fileVA.overlaps w then pageOrigin ls w else
     if !l.readable then none else
     if l.hasFile && decide (l.fileVA.pos ≤ w.pos) && decide (w.pos+w.len ≤ l.fileVA.pos+l.fileVA.len)
       then some (l.fileBase+w.pos-l.fileVA.pos)
     else (pageOrigin ls w).filter fun o => o+l.fileVA.pos == l.fileBase+w.pos) := by
  simp only [pageOrigin,List.foldl_append,List.foldl_cons,List.foldl_nil]; rfl

private theorem origin_sub (ls : List LoadPages) (w t : Span) (beg : w.pos ≤ t.pos)
    (end_ : t.pos+t.len ≤ w.pos+w.len) (positive : t.len ≠ 0) :
    ∀ pos, pageOrigin ls w = some pos → pageOrigin ls t = some (pos+(t.pos-w.pos)) := by
  have touch (s : Span) (h : s.overlaps t = true) : s.overlaps w = true := by
    simp [Span.overlaps] at h ⊢; omega
  suffices ∀ rev : List LoadPages, ∀ pos, pageOrigin rev.reverse w = some pos →
    pageOrigin rev.reverse t = some (pos+(t.pos-w.pos)) from by simpa using this ls.reverse
  intro rev
  induction rev with
  | nil => intro pos h; cases h
  | cons l ls ih =>
    simp only [List.reverse_cons,origin_append]
    intro pos h
    by_cases zw : l.zeroVA.overlaps w = true
    · simp [zw] at h
    have zt : ¬l.zeroVA.overlaps t = true := fun h => zw (touch _ h)
    simp [zw] at h
    simp [zt]
    by_cases fw : l.fileVA.overlaps w = true
    · simp [fw] at h
      cases rd : l.readable with
      | false => simp [rd] at h
      | true =>
        simp [rd] at h ⊢
        by_cases covers : (l.hasFile = true ∧ l.fileVA.pos ≤ w.pos) ∧ w.pos+w.len ≤ l.fileVA.pos+l.fileVA.len
        · simp [covers] at h
          obtain ⟨⟨file,lo⟩,hi⟩ := covers
          have ft : l.fileVA.overlaps t = true := by simp [Span.overlaps]; omega
          have lo' : l.fileVA.pos ≤ t.pos := by omega
          have hi' : t.pos+t.len ≤ l.fileVA.pos+l.fileVA.len := by omega
          simp [ft,file,lo',hi']; omega
        · simp [covers] at h
          cases orig : pageOrigin ls.reverse w with
          | none => simp [orig] at h
          | some old =>
            simp [orig] at h
            obtain ⟨rfl,align⟩ := h
            rw [ih _ orig]
            by_cases ft : l.fileVA.overlaps t = true
            · simp [ft]
              split <;> simp_all <;> omega
            · simp [ft]
    · have ft : ¬l.fileVA.overlaps t = true := fun h => fw (touch _ h)
      simp [fw] at h
      simpa [ft] using ih _ h

theorem mapped_word_exists {v : View} (f : Format)
    (large : v.runtimeBytes (some ls) bs addr (4*n) = .ok whole) (index : j < n) :
    ∃ word, v.runtimeBytes (some ls) bs (addr+4*j) 4 = .ok word ∧
      f.read whole (4*j) 4 = f.read word 0 4 := by
  suffices ∃ word, v.runtimeBytes (some ls) bs (addr+4*j) 4 = .ok word by
    obtain ⟨word,small⟩ := this
    exact ⟨word,small,mapped_word f large small index⟩
  cases orig : v.runtimeOrigin (some ls) bs addr (4*n) with
  | ok area =>
    cases po : pageOrigin ls ⟨addr,4*n⟩ with
    | none => simp [View.runtimeOrigin,po,Bind.bind,Except.bind] at orig
    | some pos =>
      by_cases fits : pos+4*n ≤ bs.size
      · have sub := origin_sub ls ⟨addr,4*n⟩ ⟨addr+4*j,4⟩ (by dsimp; omega) (by dsimp; omega) (by change 4 ≠ 0; decide) pos po
        simp only [Nat.add_sub_cancel_left] at sub
        have subFits : pos+4*j+4 ≤ bs.size := by omega
        have og : v.runtimeOrigin (some ls) bs (addr+4*j) 4 = .ok ⟨pos+4*j,4⟩ := by
          simp [View.runtimeOrigin,sub,subFits,need,Bind.bind,Except.bind,Pure.pure,Except.pure]
        exact ⟨_,by rw [View.runtimeBytes,og]; rfl⟩
      · simp [View.runtimeOrigin,po,fits,need,Bind.bind,Except.bind] at orig
  | error why =>
    have bound : addr+4*n ≤ 2^32 ∧ 4*n ≤ bs.size := by
      by_cases h : addr+4*n ≤ 2^32 ∧ 4*n ≤ bs.size
      · exact h
      · simp [View.runtimeBytes,orig,need,h,Bind.bind,Except.bind] at large
    apply runtime_ok (by omega)
    intro i hi
    rw [Nat.add_assoc]
    exact ⟨_,(runtime_reads large).2 _ (by omega)⟩

end Patchelf.Research.MappedWord
