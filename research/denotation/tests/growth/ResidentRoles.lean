import ElfTheory.VersionEdit

namespace ResidentRoles
open ElfTheory Editor.Header NeededRead NeededPool Coordinates

private def words (l : NeededRead.Layout) (index : Ref → Nat) :=
  l.refs.flatMap fun r => Word.requestAt r.word.pos (index r) r.word.len

private def protect (l : NeededRead.Layout) (keep : List Nat) (i : Nat) :=
  !writableBy l l.refs (fun r => (r.word.pos,r.word.len)) ⟨0,0⟩ keep i ||
    l.refs.any fun r => r.pool.pos ≤ i && i < r.pool.stop

/-- A certificate computed only from this input and specified scalar indices.
    Coincident operand bytes may agree; bytes observed in the frame, a retained
    coordinate or any resident reader's pool must stay at their input value. -/
def accepts (src : ByteArray) (l : NeededRead.Layout) (op : Role → ByteArray → ByteArray)
    (index : Ref → Nat) (keep : List Nat := []) : Bool :=
  let q := words l index
  decide (Consistent q) && q.all (fun (p,b) => p.elim
    (fun i => !(protect l keep i) || src[i]?.getD 0 == b) (· == b)) &&
    l.refs.all fun r => match r.name src with
      | none => false
      | some x => index r < 256 ^ r.word.len &&
        Indirect.spelling (r.pool.bytes src) (index r) == some (op r.role x)

/-- Numeric resident witnesses imply feasibility for the actual inverse. No result
    from the solver, or guessed output file, is an input to this implication. -/
theorem feasible (route : VersionOwners.route src = some l) (h : accepts src l op index keep) :
    Family.Source src l l.refs (VersionEdit.demand op) ⟨0,0⟩ keep := by
  let q := words l index
  let out := Coordinates.emit src q
  let byte (file : ByteArray) (i : Nat) := file[i]?.getD 0
  have sz : out.size = src.size := size_emit ..
  have bounds := (routeWith_bounds route).2.2
  unfold accepts at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have sat : Satisfies q (update q (byte src)) := (satisfies_update_iff ..).2 h.1.1
  have retained (i) (hi : i < src.size) (blocked : protect l keep i = true) : byte out i = byte src i := by
    rw [show byte out i = update q (byte src) i from byte_emit src q i hi]
    by_cases hit : ∃ b, (.inl i,b) ∈ q
    · obtain ⟨b,mem⟩ := hit
      have same := List.all_eq_true.mp h.1.2 (.inl i,b) mem
      have kept : src[i]?.getD 0 = b := by simpa [blocked] using same
      exact (sat _ mem).trans kept.symm
    · exact unchanged q _ i (by simpa using hit)
  apply (Family.source_iff (l := l) (keep := keep) (w := ⟨0,0⟩) (demand := VersionEdit.demand op) bounds).mpr
  refine ⟨Nat.zero_le _,out,sz,?_,?_⟩
  · intro i off
    by_cases hi : i < src.size
    · change writableBy l l.refs (fun r => (r.word.pos,r.word.len)) ⟨0,0⟩ keep i = false at off
      have eq := retained i hi (by simp [protect,off])
      have ho : i < out.size := sz ▸ hi
      simpa [byte,ho,hi] using congrArg some eq
    · have ho : ¬i < out.size := by simpa only [sz] using hi
      simp [hi,ho]
  · intro r member
    obtain ⟨hw,hp⟩ := bounds r member
    have value := List.all_eq_true.mp h.2 r member
    cases hx : r.name src with
    | none => simp [hx] at value
    | some x =>
      obtain ⟨fit,target⟩ : index r < 256^r.word.len ∧
          Indirect.spelling (r.pool.bytes src) (index r) = some (op r.role x) := by simpa [hx] using value
      have encoded : Word.readAt out r.word.pos r.word.len = some (index r) := by
        have digits := (Word.requestAt_iff (byte out) r.word.pos (index r) r.word.len fit).mp (by
          rintro ⟨i | k,b⟩ mem
          · have small := Word.mem_requestAt _ _ _ mem
            exact (byte_emit src q i (by dsimp [Area.stop] at hw; omega)).trans
              (sat _ (List.mem_flatMap.mpr ⟨r,member,mem⟩))
          · exact sat _ (List.mem_flatMap.mpr ⟨r,member,mem⟩))
        change r.word.pos + r.word.len ≤ src.size at hw
        simpa [Word.readAt,sz,hw,byte] using digits
      have pool_eq : r.pool.bytes out = r.pool.bytes src := by
        have same : Spelling.pool r.pool.pos r.pool.len (byte out) = Spelling.pool r.pool.pos r.pool.len (byte src) := by
          apply congrArg List.toByteArray
          apply List.map_congr_left
          intro i mem
          have ⟨lo,hi⟩ := List.mem_range'_1.mp mem
          apply retained i (by dsimp [Area.stop] at hp; omega)
          have enrolled : l.refs.any (fun a => a.pool.pos ≤ i && i < a.pool.stop) :=
            List.any_eq_true.mpr ⟨r,member,by simp [Area.stop,lo,hi]⟩
          simp [protect,enrolled]
        simpa only [byte,Spelling.pool_file _ _ _ (sz ▸ hp),Spelling.pool_file _ _ _ hp,Area.bytes,Area.stop] using same
      refine ⟨x,hx,?_⟩
      change (Word.readAt out r.word.pos r.word.len).bind (Indirect.spelling (r.pool.bytes out)) = _
      simpa [encoded,pool_eq,VersionEdit.demand] using target

theorem transform (route : VersionOwners.route src = some l) (h : accepts src l op index keep) :
    ∃ out xs, VersionEdit.transform? src op ⟨0,0⟩ keep = some out ∧ out.size = src.size ∧
      (∀ i ∈ keep, out[i]? = src[i]?) ∧ VersionOwners.observe src = some xs ∧
      VersionOwners.observe out = some (xs.map fun (r,x) => (r,op r x)) :=
  VersionEdit.transform_realizes src route (feasible route h)

end ResidentRoles

open ElfTheory NeededRead ResidentRoles

/-- The compact package replay supplies the archived constructor’s actual staged file. -/
def main (args : List String) : IO UInt32 := do
  let [input,out] := args | return 2
  let src ← IO.FS.readBinFile input
  let some layout := VersionOwners.route src | return 3
  let want (r : Role) (s : ByteArray) := if r == .runpath then "$ORIGIN".toUTF8 else
    VersionEdit.change (fun x => if x == "libold.so".toUTF8 then "box".toUTF8 else x) r s
  let index (target path : Nat) (r : Ref) := if r.role == .runpath then path else
    if r.name src == some "libold.so".toUTF8 then target else (Word.readAt src r.word.pos r.word.len).getD 0
  let some dep := layout.refs.find? (fun r => r.role == .needed) | return 4
  let some path := layout.refs.find? (fun r => r.role == .runpath) | return 5
  let chosen := index 31 23
  let readings := layout.refs.map fun r => (r.word.pos,r.word.len,Word.readAt src r.word.pos r.word.len,chosen r)
  let keep := [dep.word.pos+1,path.word.pos+1]
  let decisions := ([ (31,23,keep),(13,23,keep),(31,31,keep),(31,23,[dep.word.pos]),(31,23,[path.word.pos])] : List (Nat × Nat × List Nat)).map fun (t,p,k) => accepts src layout want (index t p) k
  IO.println s!"Staged role operands (position, width, staged index, witness index): {readings}"
  IO.println s!"Resident certificates (accepted, wrong dependency, wrong path, held dependency, held path): {decisions}"
  unless decisions == [true,false,false,false,false] do return 6
  for k in [dep.word.pos,path.word.pos] do
    if (VersionEdit.transform? src want ⟨0,0⟩ [k]).isSome then return 8
  let some result := VersionEdit.transform? src want ⟨0,0⟩ keep | return 7
  IO.FS.writeBinFile out result
  return 0
