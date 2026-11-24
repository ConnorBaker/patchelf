import Windows
open WindowFile Editor Editor.Header Editor.ResolutionNote Editor.Section
namespace Joint
set_option linter.unusedSimpArgs false
/-- The geometry test is on the constructed LOAD coordinates and the final extent. -/
def originAt (size : Nat) (ps : Array Entry) (p : Entry) (page : Nat) :=
  ps.findSome? fun l =>
    let off := p.va+l.file.pos-l.va
    if l.kind == 1 && p.va+l.file.pos ≥ l.va && off+p.file.len ≤ size &&
        filePagesWith ps page (fun flags => flags &&& 4 != 0) off p.va p.file.len then some off else none
private theorem mappedAll {α β} {g : α → Except String β} {xs : List α} {v}
    (h : ∀ x ∈ xs, g x = .ok v) : xs.mapM g = .ok (List.replicate xs.length v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.mapM_cons,h x (by simp),ih (fun i hi => h i (by simp [hi])),List.length_cons,List.replicate_succ,bind,Except.bind,pure,Except.pure]
theorem mappedByOrigins {out : ByteArray} {ps : Array Entry} {p : Entry} {record : ByteArray}
    (size : p.file.len == p.extent) (pages : (pageSizes.filter (compatible ps)).isEmpty = false)
    (hs : ∀ page ∈ pageSizes.filter (compatible ps), originAt out.size ps p page = some p.file.pos)
    (back : p.file.bytes out = record) :
    mappedNotes out ps p = .ok (List.replicate (pageSizes.filter (compatible ps)).length record) := by
  simp only [mappedNotes,size,pages,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  apply mappedAll
  intro page hp
  change (do let some pos := originAt out.size ps p page | throw "unmapped runtime note"
             return out.extract pos (pos+p.file.len) : Except String ByteArray) = _
  rw [hs page hp]
  exact congrArg Except.ok back
theorem skip {xs : List α} {ys : List α} {g : α → β → Except String (ForInStep β)} {a}
    (h : ∀ x ∈ xs, g x a = .ok (.yield a)) : forIn (xs++ys) a g = forIn ys a g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.forIn_cons,h x (by simp),ih (fun i hi => h i (by simp [hi])),bind,Except.bind]
theorem singleRead {out desc record : ByteArray} {fmt : Format} {ps : Array Entry} {pt : Area}
    {named active : Entry} {before : List Entry} {n : Nat}
    (formatEq : format out = fmt) (name : Section.named? out sectionName = .ok (some named))
    (namedBytes : named.file.bytes out = record) (namedDecode : (scan fmt record 4 true).1.head? = some desc)
    (table : Section.rows out true = .ok (pt,ps)) (shape : ps.toList = before ++ [active])
    (absent : ∀ e ∈ before, (e.kind != 4) = true)
    (eligible : (active.kind != 4 || active.extent == 0 || !covered ps active ||
      (active.alignment ≥ 4 && active.alignment &&& (active.alignment-1) != 0)) = false)
    (worlds : mappedNotes out ps active = .ok (List.replicate (n+1) record))
    (runtimeDecode : (scan fmt record active.alignment).1 = [desc]) (valid : validDescriptor desc = true) :
    inspect out = .ok ⟨some (some desc),[desc]⟩ := by
  simp only [inspect,formatEq,name,table,Option.map_some,namedBytes,namedDecode,bind,Except.bind]
  rw [←Array.forIn_toList,shape,skip]
  · simp only [List.forIn_cons,eligible,Bool.false_eq_true,↓reduceIte]
    simp [worlds,runtimeDecode,valid,List.map_replicate,List.head?_replicate,List.all_replicate,bind,Except.bind,pure,Except.pure]
  · intro e he
    simp [absent e he,pure,Except.pure]
theorem nameExtension {ss srcRows : Array Entry} {before : List Entry} {last : Entry} {base : ByteArray}
    (shape : ss[1:].toList = before ++ [last])
    (indices : before.map (·.nameIndex) = srcRows[1:].toList.map (·.nameIndex))
    (absent : (srcRows[1:].toList.map (·.nameIndex)).all (fun i => (StringPool.lookup base i).toOption.any (· != sectionName)))
    (index : last.nameIndex = base.size) :
    findNamed? sectionName ss (base++sectionName.push 0) = .ok (some last) := by
  unfold findNamed?
  simp only [Subarray.forIn_eq_forIn_toList,shape]
  rw [skip]
  · have new := StringPool.allocated base sectionName (by decide +kernel)
    simp [List.forIn_cons,index,new,bind,Except.bind,pure,Except.pure]
  · intro e he
    have member := List.mem_map_of_mem (f := Entry.nameIndex) he
    rw [indices] at member
    have ok := List.all_eq_true.mp absent _ member
    cases h : StringPool.lookup base e.nameIndex with
    | error err => simp [h,Except.toOption] at ok
    | ok n =>
      have diff : n ≠ sectionName := by simpa [h,Except.toOption] using ok
      have holds := StringPool.retained base (sectionName.push 0) h
      simp [holds,diff,bind,Except.bind,pure,Except.pure]
theorem generatedName {b : ByteArray} {q : Reads} {area entries owner elected base}
    (eq : q = original b) (size : 64 ≤ q.len) (table : tableAt q false = .ok (area,entries))
    (names : Section.stringTable (head q) entries = .ok owner)
    (held : readArea q owner.file = base++sectionName.push 0)
    (read : findNamed? sectionName entries (base++sectionName.push 0) = .ok (some elected)) :
    Section.named? b sectionName = .ok (some elected) := by
  subst q
  exact (named_correct size table).trans (by simp only [namedAt,names,bind,Except.bind,held,read])
end Joint
