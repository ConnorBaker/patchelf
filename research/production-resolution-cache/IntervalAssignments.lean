import Editor.Frame

namespace IntervalAssignments
open Editor.Header

abbrev site (w : Nat × ByteArray) : Area := ⟨w.1,w.2.size⟩

/-- Two prescribed byte strings must agree wherever their file intervals intersect. -/
def compatibleWrites (w v : Nat × ByteArray) : Bool :=
  let lo := max v.1 w.1
  let hi := min (v.1+v.2.size) (w.1+w.2.size)
  lo ≥ hi || w.2.extract (lo-w.1) (hi-w.1) == v.2.extract (lo-v.1) (hi-v.1)

private theorem subread {w : Nat × ByteArray} (read : (site w).bytes src = w.2)
    (start : w.1 ≤ lo) (ordered : lo ≤ hi) (stop : hi ≤ w.1+w.2.size) :
    src.extract lo hi = w.2.extract (lo-w.1) (hi-w.1) := by
  have h := congrArg (fun b : ByteArray => b.extract (lo-w.1) (hi-w.1)) read
  simpa only [site,Area.bytes,Area.stop,ByteArray.extract_extract,
    Nat.add_sub_of_le start, Nat.add_sub_of_le (Nat.le_trans start ordered), Nat.min_eq_left stop] using h

private theorem permits {w : Nat × ByteArray} (read : (site w).bytes src = w.2) (v : Nat × ByteArray) :
    preserves src [site w] [v] = compatibleWrites w v := by
  obtain ⟨i,b⟩ := v
  simp only [preserves, List.all_cons, List.all_nil, Bool.and_true, site, Area.stop,
    Std.Rco.HasRcoIntersection.intersection, compatibleWrites]
  by_cases overlap : max i w.1 ≤ min (i+b.size) (w.1+w.2.size)
  · rw [subread read (Nat.le_max_right _ _) overlap (Nat.min_le_right _ _)] <;> rfl
  · simp [show max i w.1 ≥ min (i+b.size) (w.1+w.2.size) by omega]

private theorem compatible_of_reads {w v : Nat × ByteArray} (one : (site w).bytes out = w.2)
    (two : (site v).bytes out = v.2) : compatibleWrites w v := by
  unfold compatibleWrites
  by_cases free : max v.1 w.1 ≥ min (v.1+v.2.size) (w.1+w.2.size)
  · simp [free]
  · have ordered : max v.1 w.1 ≤ min (v.1+v.2.size) (w.1+w.2.size) := by omega
    simp only [free,decide_false,Bool.false_or,beq_iff_eq]
    exact
      (subread one (Nat.le_max_right _ _) ordered (Nat.min_le_right _ _)).symm.trans
        (subread two (Nat.le_max_left _ _) ordered (Nat.min_le_left _ _))

def feasible (src : ByteArray) (writes : Writes) (held : List Area) :=
  decide (writes.Pairwise (fun w v => compatibleWrites w v)) && writes.all (fun w => (site w).stop ≤ src.size) &&
  held.all (fun a => a.stop ≤ src.size) && preserves src held writes

theorem installed (src : ByteArray) (ws : Writes) (pieces : ws.Pairwise (fun w v => compatibleWrites w v))
    (ends : ∀ w ∈ ws, (site w).stop ≤ src.size) :
    (emit src ws).size = src.size ∧ ∀ w ∈ ws, (site w).bytes (emit src ws) = w.2 := by
  induction ws generalizing src with
  | nil => simp [emit]
  | cons w ws ih =>
    obtain ⟨pos,b⟩ := w
    have bound := ends (pos,b) (.head _)
    let mid := b.copySlice 0 src pos b.size
    obtain ⟨pre,old,post,base,width,hs,hw⟩ := splitWrite src b pos bound
    have sz : mid.size = src.size := by
      change (b.copySlice 0 src pos b.size).size = src.size
      rw [← hw,← hs]; simp [width]
    obtain ⟨later,tail⟩ := List.pairwise_cons.mp pieces
    obtain ⟨n,each⟩ := ih mid tail (fun v m => sz ▸ ends v (.tail _ m))
    refine ⟨n.trans sz,fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | m
    · have written : (Area.mk pos b.size).bytes mid = b := by
        change (b.copySlice 0 src pos b.size).extract pos (pos+b.size) = b
        rw [←hw,←base,ByteArray.extract_append,ByteArray.extract_append_eq_right rfl rfl]
        simp
      have keep : preserves mid [site (pos,b)] ws := by
        apply List.all_eq_true.mpr
        intro v mem
        simpa [preserves] using (permits (w := (pos,b)) written v).trans (later v mem)
      exact (OldStorage.emit_keeps mid ws _ (site (pos,b)) keep (.head _) (by simpa [sz] using bound)).trans written
    · exact each _ m

/-- Geometry and original read permissions alone determine the bytes of every
    installed and retained region, independently of the desired note reading. -/
theorem realizes (license : feasible src writes held) :
    let out := emit src writes
    out.size = src.size ∧ (∀ w ∈ writes, (site w).bytes out = w.2) ∧
      ∀ a ∈ held, a.bytes out = a.bytes src := by
  obtain ⟨⟨⟨split,ends⟩,bounded⟩,read⟩ := (by simpa only [feasible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using license : ((_ ∧ _) ∧ _) ∧ _)
  obtain ⟨sz,written⟩ := installed src writes split ends
  exact ⟨sz,written,fun a m => OldStorage.emit_keeps src writes held a read m (bounded a m)⟩

/-- For in-bounds demands, pairwise agreement and the original subscribers'
    permissions characterize existence of a same-size file realizing all reads. -/
theorem feasible_iff
    (fits : ∀ w ∈ writes, (site w).stop ≤ src.size)
    (bounds : ∀ a ∈ held, a.stop ≤ src.size) :
    feasible src writes held ↔ ∃ out : ByteArray, out.size = src.size ∧
      (∀ w ∈ writes, (site w).bytes out = w.2) ∧
      ∀ a ∈ held, a.bytes out = a.bytes src := by
  constructor
  · exact fun license => ⟨_,realizes license⟩
  rintro ⟨out,_,written,kept⟩
  have agree := List.pairwise_of_forall_mem_list (l := writes)
    (fun w m v n => compatible_of_reads (written w m) (written v n))
  simp only [feasible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨agree,fits⟩,bounds⟩,List.all_eq_true.mpr ?_⟩
  rintro ⟨i,b⟩ mem
  apply List.all_eq_true.mpr
  intro a h
  let w := (a.pos,a.bytes src)
  have len : (a.bytes src).size = a.len := by
    have stop : a.pos+a.len ≤ src.size := bounds a h
    simp [Area.bytes,Area.stop,ByteArray.size_extract,Nat.min_eq_left stop]
  have area : site w = a := by cases a; simp_all [w,site]
  have read : (site w).bytes src = w.2 := by rw [area]
  have installed : (site w).bytes out = w.2 := by rw [area]; exact kept a h
  have sat := (permits read (i,b)).trans (compatible_of_reads installed (written (i,b) mem))
  simpa only [preserves,List.all_cons,List.all_nil,Bool.and_true,area] using sat

end IntervalAssignments
