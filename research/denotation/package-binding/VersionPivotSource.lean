import ElfTheory.FirstPath
open ElfTheory Editor Editor.Header

namespace VersionPivotSource

private theorem legacy_gate (o : Removal.Original src (!editFormat src)) (format : editFormat src = true)
    (rows : NeededRead.values o.rows 15 = [i]) (absent : NeededRead.values o.rows 29 = [])
    (cache : ResolutionNote.inspect src = .ok ⟨none,[]⟩) :
    Addition.changesPath? src name false = some true := by
  unfold Addition.changesPath? Addition.pathAction?
  rw [o.selected]
  simp [ Addition.pathSelection,Addition.Selection.tag,format,rows,absent,cache,Option.attach,Except.toOption,guard]

theorem direct_impossible (o : Removal.Original src) (absent : NeededRead.values o.rows 29 = []) :
    ¬ Addition.FittingSource false (s : PathFitting.Slot src name) := by
  rintro ⟨o',spans,_,_,ready⟩
  cases Option.some.inj (o'.selected.symm.trans o.selected)
  have g := ready.2.2.2.2.2.1
  change NeededRead.values o.rows 29 = [_] at g
  simp_all

theorem no_first (o : Removal.Original src true) (legacy : (15,i) ∈ o.rows) :
    FirstPath.choose? src name = none := by
  have stop : (o.rows.all (fun r => r.1 != 15 && r.1 != 29)) = false := by
    apply Bool.eq_false_iff.mpr
    intro accepts
    have h := List.all_eq_true.mp accepts (15,i) legacy
    simp at h
  simp [FirstPath.choose?,FirstPath.original?,o.selected,stop,guard,failure,Alternative.failure]

private theorem header_format (b : ByteArray) :
    editFormat ((Area.mk 0 64).bytes b) = editFormat b := by
  have eq (i : Nat) (h : i < 64) : (b.extract 0 64)[i]? = b[i]? := by
    by_cases hi : i < b.size
    · have inHead : i < (b.extract 0 64).size := by simp [ByteArray.size_extract]; omega
      simp [getElem?_pos (b.extract 0 64) i inHead,getElem?_pos b i hi,ByteArray.getElem_extract]
    · have outside : ¬ i < (b.extract 0 64).size := by simp [ByteArray.size_extract]; omega
      simp [getElem?_neg (b.extract 0 64) i outside,getElem?_neg b i hi]
  simp [editFormat,Area.bytes,Area.stop,eq 4 (by decide),eq 5 (by decide)]

private theorem reindex {b c : Bool} (h : b = c) (o : Removal.Original src b) :
    ∃ m : Removal.Original src c, m.rows = o.rows := by cases h; exact ⟨o,rfl⟩

private abbrev trace (o : Removal.Original src) := o.routing ++ (ResolutionNote.noteState src.size).spans src
/-- Single projected DYNAMIC plus original byte grants suffice to elect the post-pointer original
    and licence the default retag. No reopened ELF or successful path schedule occurs in a premise. -/
theorem pivot_gate (o : Removal.Original src) (ws : Writes) (after : List Removal.Row)
    (sized : (View.schedule src ws).size = src.size)
    (fmt : editFormat ((View.schedule src ws).area ⟨0,64⟩) = true)
    (encoded : DynamicRows.scan o.root.f ((View.schedule src ws).area o.root.named.file) = .ok after)
    (keys : Removal.key after = Removal.key o.rows) (names : Removal.names o.tables after = some o.lines)
    (old : NeededRead.values after 15 = [i]) (absent : NeededRead.values after 29 = [])
    (free : ResolutionNote.inspect src = .ok ⟨none,[]⟩)
    (bounds : ∀ a ∈ trace o, a.stop ≤ src.size) (paid : preserves src (trace o) ws) :
    let mid := emit src ws
    (∃ m : Removal.Original mid, Removal.original? mid = some m ∧ m.root = o.root ∧
      m.rows = after ∧ m.tables = o.tables ∧ m.lines = o.lines) ∧
    ResolutionNote.state mid = ResolutionNote.state src ∧ Addition.changesPath? mid name false = some true := by
  simp only [View.schedule_eq,View.source_size,View.area_source,header_format] at sized fmt encoded
  let mid := emit src ws
  have kept (a) (h : a ∈ trace o) : a.bytes mid = a.bytes src := OldStorage.emit_keeps _ _ _ _ paid h (bounds a h)
  have dir := (Removal.roots src.size).run.locality src mid (fun a h => kept a (List.mem_append_left _ (List.mem_append_left _ h)))
  have pools := (Removal.pools o.root (Removal.key o.rows)).run.locality src mid (fun a h => kept a (List.mem_append_left _ (List.mem_append_right _ h)))
  have notes := (ResolutionNote.noteState src.size).locality src mid (fun a h => kept a (List.mem_append_right _ h))
  have size : mid.size = src.size := sized
  have cache : ResolutionNote.state mid = ResolutionNote.state src := by simpa only [ResolutionNote.state,View.source_size,size] using notes
  let m : Removal.Original mid := ⟨o.root,after,o.tables,o.lines,by rw [size,dir,o.directory],encoded,by rw [keys,pools,o.poolRead],names⟩
  refine ⟨⟨m,m.selected,rfl,rfl,rfl,rfl⟩,cache,?_⟩
  have ordinary : (!editFormat mid) = false := by simp [mid,fmt]
  obtain ⟨atFormat,rowEq⟩ := reindex ordinary.symm m
  change atFormat.rows = after at rowEq
  apply legacy_gate atFormat fmt (by rw [rowEq]; exact old) (by rw [rowEq]; exact absent)
  have observed : (ResolutionNote.inspect mid).toOption = some ⟨none,[]⟩ := by
    rw [← ResolutionNote.state_fst,cache,ResolutionNote.state_fst,free]; rfl
  cases read : ResolutionNote.inspect mid with
  | error e => rw [read] at observed; contradiction
  | ok v => rw [read] at observed; exact congrArg Except.ok (Option.some.inj observed)

private theorem ok_of_some {e : Except String α} (h : e.toOption = some x) : e = .ok x := by
  cases e <;> simp_all [Except.toOption]

end VersionPivotSource

open VersionPivotSource in
def main (args : List String) : IO Unit := do
  for a in args do
    let b ← IO.FS.readBinFile a
    let some o := Removal.original? b | throw (IO.userError "elect")
    let n := "$ORIGIN/new".toUTF8
    let [((_,_),j)] := o.rows.zipIdx.filter (fun r => r.1.1 == 0x6ffffff0) | throw (IO.userError "VERSYM")
    let [tab] := o.root.sections.toList.filter (·.kind == 0x6fffffff) | throw (IO.userError "declared")
    let after := o.rows.map (fun (tag,val) => (tag,if tag == 0x6ffffff0 then tab.va else val))
    let ws := [(o.root.named.file.pos + (2*j+1)*o.root.f.width,o.root.f.encode tab.va o.root.f.width)]
    let v := View.schedule b ws
    let [i] := NeededRead.values after 15 | throw (IO.userError "original RPATH")
    if h : v.size = b.size ∧ editFormat (v.area ⟨0,64⟩) = true ∧
        (DynamicRows.scan o.root.f (v.area o.root.named.file)).toOption = some after ∧
        Removal.key after = Removal.key o.rows ∧ Removal.names o.tables after = some o.lines ∧
        NeededRead.values after 15 = [i] ∧ NeededRead.values after 29 = [] ∧
        (ResolutionNote.inspect b).toOption = some ⟨none,[]⟩ ∧ (∀ a ∈ trace o, a.stop ≤ b.size) ∧ preserves b (trace o) ws then
      let ⟨sz,fmt,scan,keys,names,old,absent,free,room,paid⟩ := h
      have _ := pivot_gate (name := n) o ws after sz fmt (ok_of_some scan) keys names old absent (ok_of_some free) room paid
      IO.println s!"{a} original-only pointer transport passed"
    else throw (IO.userError "original-only pointer transport failed")
