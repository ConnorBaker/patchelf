import ElfPairExtent
import ElfTheory.Interpreter

namespace ElfPairExtent
open ElfTheory Editor Editor.Header

/-- Every and only the kernel-bounded nominal widths compatible with the elected
    original bytes enter the location search. A relocated directory writes a new word. -/
theorem width_iff (s : Source src) (small : wire ≤ 4096) :
    (∃ c ∈ choices src s wire fixed, c.nominal = n) ↔ wire ≤ n ∧ n ≤ 4096 ∧
      (!fixed || preserves src s.held [s.original.root.f.putWord s.program.base (s.original.root.f.rowSize true) n]) := by
  unfold choices
  simp only [List.mem_mergeSort,List.mem_filterMap,List.mem_range'_1]
  constructor
  · rintro ⟨c,⟨k,⟨lo,hi⟩,eq⟩,rfl⟩
    split at eq
    · rename_i ok
      cases eq
      exact ⟨lo,by change k ≤ 4096; omega,ok⟩
    · nomatch eq
  · rintro ⟨lo,hi,ok⟩
    refine ⟨forWidth (prefixes (s.tail.file.bytes src) wire) wire n,⟨n,⟨lo,by omega⟩,?_⟩,rfl⟩
    simp [ok]

/-- The finite search bounds follow from the actual kernel reading, including
    the final byte distinct from the prefix ending at the first NUL. -/
theorem kernel_bounds {f : Interpreter.Field C} {file : C → UInt8} {path : List UInt8}
    (hit : f.read file = some path) : path.length+1 ≤ f.body.length+1 ∧ f.body.length+1 ≤ 4096 := by
  obtain ⟨_,req,_⟩ := (Interpreter.read_iff _ _ _).mp hit
  unfold Interpreter.Field.requirements at req
  split at req <;> simp_all <;> omega

private theorem split_stored (file : ByteArray) (pos : Nat) (a b : ByteArray)
    (stored : (Area.mk pos (a ++ b).size).bytes file = a ++ b) :
    (Area.mk pos a.size).bytes file = a ∧ (Area.mk (pos+a.size) b.size).bytes file = b := by
  have piece (i : Nat) (x : ByteArray) (fit : i+x.size ≤ (a ++ b).size)
      (read : (a ++ b).extract i (i+x.size) = x) : (Area.mk (pos+i) x.size).bytes file = x := by
    have h := congrArg (fun d : ByteArray => d.extract i (i+x.size)) stored
    simp only [Area.bytes,Area.stop,ByteArray.extract_extract,Nat.min_eq_left (show pos+i+x.size ≤ pos+(a++b).size by omega),
      ←Nat.add_assoc,read] at h
    exact h
  exact ⟨by simpa using piece 0 a (by simp) (ByteArray.extract_append_eq_left (by simp)),
    piece _ b (by simp) (ByteArray.extract_append_eq_right rfl (by simp))⟩

/-- Concrete bytes installed by the command chosen in the public result, including
    both requested terminated names, the actual serialized DYNAMIC, and original subscribers. -/
def Published (b : Built src path interp) (out : ByteArray) :=
  let p := b.plan
  let poolAt := src.size+p.before.size
  (Area.mk p.atRows p.rows.size).bytes out = p.rows ∧
  (Area.mk poolAt p.pool.size).bytes out = p.oldPool ++ path.push 0 ∧
  (Area.mk (poolAt+p.pool.size) (interp.push 0).size).bytes out = interp.push 0 ∧
  ∀ a ∈ b.held, a.bytes out = a.bytes src

theorem Built.published (b : Built src path interp) : Published b (emit src b.writes) := by
  let p := b.plan
  obtain ⟨rows,bytes,_⟩ := FirstPathSource.installed src p.rows p.suffix p.atRows p.metadata b.room b.metadata
  obtain ⟨_,body⟩ := split_stored _ _ p.before _ bytes
  obtain ⟨pool,rest⟩ := split_stored _ _ p.pool _ body
  obtain ⟨interpAt,_⟩ := split_stored _ _ (interp.push 0) _ rest
  exact ⟨rows,pool,interpAt,fun _ ha => b.keeps ha⟩

/-- The original width election has already acquired opaque NOTE origins and fixed
    subscribers. Re-electing additional readers later retains every original area. -/
theorem original_areas {s : Source src} {b : Built src path interp}
    (chosen : proposals src path interp s = some b) (ha : a ∈ s.held) :
    a.bytes (emit src b.writes) = a.bytes src := by
  have ⟨_,_,w⟩ := List.exists_of_findSome?_eq_some chosen
  have ⟨_,_,atWidth⟩ := List.exists_of_findSome?_eq_some w
  have ⟨_,_,fills⟩ := List.exists_of_findSome?_eq_some atWidth
  have ⟨_,_,assignment⟩ := List.exists_of_findSome?_eq_some fills
  obtain ⟨p,_,q⟩ := Option.bind_eq_some_iff.mp assignment
  unfold qualify at q
  obtain ⟨enrolled,_,q⟩ := Option.bind_eq_some_iff.mp q
  obtain ⟨rowHeld,_,q⟩ := Option.bind_eq_some_iff.mp q
  split at q
  · cases q
    apply Built.keeps
    simp [ha]
  · nomatch q

/-- A particular admitted nominal width, original LOAD geometry and symbol transport,
    the original startup/byte readers and overlap permissions suffice for the ordinary
    choice. A different earlier candidate may be the one the command actually publishes. -/
theorem from_original {s : Source src} {p : Proposal path interp} {c : Extent}
    (original : acquire src path interp = some s) (dir : d ∈ directories src s)
    (width : c ∈ choices src s (interp.size+1) d.isNone) (inside : idx ∈ locations src path interp s d)
    (fill : pad ∈ fillings (s.tail.file.bytes src) (interp.size+1) c.nominal)
    (geometry : offer src path interp s c d idx pad = some p)
    (enrolled : FirstPathO32.protect? src s.original.root s.original.rows p.programs (p.areas src) = some affected)
    (startup : Removal.licensesStartup? src s.original.root s.original.rows p.after (s.held++affected).eraseDups
      (processorTag := Dynamic.Linkage.o32Tag) = some rowHeld)
    (compatible : p.permitted src (s.held++affected).eraseDups rowHeld) :
    ∃ b : Built src path interp, build? src path interp = some b ∧
      edit? src path interp = some (emit src b.writes) ∧ Published b (emit src b.writes) := by
  have paid : (qualify src s p).isSome := by simp [qualify,enrolled,startup,compatible]
  have atWidth : (place src path interp s c d idx).isSome := by
    refine List.findSome?_isSome_iff.mpr ⟨pad,fill,?_⟩
    simpa [geometry] using paid
  have atIndex := (List.findSome?_isSome_iff (f := fun c => place src path interp s c d idx)).mpr ⟨c,width,atWidth⟩
  have atMode := (List.findSome?_isSome_iff (f := fun i => (choices src s (interp.size+1) d.isNone).findSome?
    (fun c => place src path interp s c d i))).mpr ⟨idx,inside,atIndex⟩
  have used : (proposals src path interp s).isSome := List.findSome?_isSome_iff.mpr ⟨d,dir,atMode⟩
  obtain ⟨b,selected⟩ := Option.isSome_iff_exists.mp used
  have found : build? src path interp = some b := by simpa [build?,original] using selected
  exact ⟨b,found,by simp [edit?,found],b.published⟩

end ElfPairExtent
