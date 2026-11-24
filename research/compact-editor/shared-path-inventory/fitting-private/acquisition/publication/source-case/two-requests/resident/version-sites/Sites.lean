import Optic
open Editor Header Versions Acquisition
namespace VersionOptic

def numeric (f : Format) (bs : ByteArray) := (f.read bs 0 4).toOption.getD 0

theorem fieldValue (f : Format) (b : ByteArray) (off : Nat) (inFile : off+4 ≤ b.size) :
    eval b (field f off 4) = .ok (numeric f ((⟨off,4⟩ : Area).bytes b)) := by
  let bs := (⟨off,4⟩ : Area).bytes b
  have width : bs.size = 4 := by simp [bs,Area.bytes,Area.stop,ByteArray.size_extract,Nat.min_eq_left inFile]
  have ex : ∃ n, f.read bs 0 4 = .ok n := by
    simp only [Format.read,word,Nat.zero_add,width,Nat.lt_irrefl,ite_false,
      Std.Legacy.Range.forIn_eq_forIn_range']
    exact ⟨_,rfl⟩
  obtain ⟨n,hn⟩ := ex
  unfold field
  rw [evalBind]
  change eval b (liftExcept (f.read bs 0 4)) = .ok (numeric f bs)
  rw [hn]; simp [numeric,hn,Except.toOption]; rfl

/-- The field roles and file positions are selected by the original structure.
    A proposed index does not feed another count, offset, or record election. -/
theorem wordsFrom (f : Format) (b : ByteArray) (pos size count : Nat) (definition : Bool) (room : pos+size ≤ b.size) :
    eval b (layout (fun k => field f k 4) f b.size pos size count definition) = (eval b (sites f b.size pos size count definition)).map
      (List.map (valueAt (fun off => numeric f ((⟨off,4⟩ : Area).bytes b)))) :=
  layoutMap _ _ _ _ _ _ _ _ _ (fun k hk => fieldValue f b k (Nat.le_trans hk room))

theorem bounded {f : Format} {b : ByteArray} {length pos size count : Nat} {definition : Bool} {ss}
    (shape : eval b (sites f length pos size count definition) = .ok ss) :
    ∀ s ∈ ss, s.2.1 + 4 ≤ pos+size := by
  let get (p : Nat) : Reading Bool := pure (decide (p+4 ≤ pos+size))
  have keep := layoutMap b f length pos size count definition get (fun _ => true) (by
    intro p h; simp [get,h])
  have actual := layoutMap b f length pos size count definition get (fun p => decide (p+4 ≤ pos+size)) (by intro p _; rfl)
  rw [shape] at keep actual
  have same := Except.ok.inj (actual.symm.trans keep)
  intro s hs
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  have := congrArg (fun xs => ((xs[i]?).map (fun x => x.2.2))) same
  simpa [valueAt,List.getElem?_map,getElem?_pos ss i hi] using this

private theorem valued (ss : List (Named Unit)) (b : ByteArray) (f : Format) (h : ∀ s ∈ ss, s.2.1+4 ≤ b.size) :
    eval b (ss.mapM (m := Reading) (fun s => do return (s.1,s.2.1,← field f s.2.1 4))) =
      .ok (ss.map (valueAt (fun p => numeric f ((⟨p,4⟩ : Area).bytes b)))) := by
  let read (s : Named Unit) : Reading (Named Nat) := do return (s.1,s.2.1,← field f s.2.1 4)
  let val := valueAt (fun p => numeric f ((⟨p,4⟩ : Area).bytes b))
  have loop (rs : List (Named Unit)) (acc : List (Named Nat))
      (fits : ∀ s ∈ rs, s.2.1+4 ≤ b.size) : eval b (List.mapM.loop read rs acc) = .ok (acc.reverse ++ rs.map val) := by
    induction rs generalizing acc with
    | nil => simp [List.mapM.loop]
    | cons s tail ih =>
      simp only [List.mapM.loop,read,evalBind,evalPure,fieldValue _ _ _ (fits _ List.mem_cons_self)]
      change eval b (List.mapM.loop read tail (val s :: acc)) = _
      rw [ih _ (fun x hx => fits _ (List.mem_cons_of_mem _ hx))]; simp
  exact loop ss [] h

theorem staged_same (f : Format) (b : ByteArray) (pos size count : Nat) (definition : Bool) :
    eval b (wordQuery f b.size pos size count definition) = eval b (layout (fun k => field f k 4) f b.size pos size count definition) := by
  by_cases room : pos+size ≤ b.size
  · rw [wordsFrom _ _ _ _ _ _ room]
    simp only [wordQuery,evalBind]
    cases h : eval b (sites f b.size pos size count definition) with
    | error => rfl
    | ok ss => exact valued ss b f (fun s mem => Nat.le_trans (bounded h s mem) room)
  · have bad : pos+size > b.size := by omega
    simp only [wordQuery,sites,layout,bad,ite_true,evalBind,evalThrow]
    rfl
end VersionOptic
