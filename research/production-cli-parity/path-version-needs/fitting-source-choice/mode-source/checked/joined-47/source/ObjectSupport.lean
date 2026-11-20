import VirtualRecord
import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView StoredNeeded
namespace VersionSupport
set_option maxHeartbeats 300000
attribute [local irreducible] Format.field

theorem objectRows_eq (wholeNoteRole : Bool) (v : View) (src dst : ByteArray) (limit : Nat) (ro : Bool)
    (table count : Nat) (a b : Nat → Slot → Nat) (initial : List ObjectLocation)
    (skipA skipB : Nat → Bool)
    (skip : ∀ j < count, skipA j = skipB j)
    (sym : ∀ j < count, a j = b j)
    (fields : ∀ i, v.sections[i]?.isSome = true →
      v.format.field dst v.format.sectionTable (v.shBase i) .flags =
      v.format.field src v.format.sectionTable (v.shBase i) .flags) :
    objectRowsAt wholeNoteRole v dst limit ro table count a initial skipA =
      objectRowsAt wholeNoteRole v src limit ro table count b initial skipB := by
  simp only [objectRowsAt,Std.Legacy.Range.forIn_eq_forIn_range']
  congr 1
  apply List.forIn'_congr rfl rfl
  intro j hj acc
  dsimp only
  rw [sym j (by simpa using hj),skip j (by simpa using hj)]
  split <;> rename_i hs
  · rfl
  · split <;> rename_i ht
    · rfl
    · simp only [bind,Except.bind,pure,Except.pure]
      congr 1
      funext ignored
      split <;> rename_i hi
      · rfl
      · cases get : v.sections[b j Slot.link]? with
        | none => rfl
        | some owner =>
          have valid : v.sections[(b j) Slot.link]?.isSome = true := by simp [get]
          rw [fields _ valid]


theorem objectLocations_eq (wholeNoteRole : Bool) (v : View) (src dst : ByteArray) (size : dst.size = src.size)
    (limit : Nat) (ro : Bool) (skipA skipB : Nat → Nat → Bool)
    (fields : ∀ i, v.sections[i]?.isSome = true →
      v.format.field dst v.format.sectionTable (v.shBase i) =
      v.format.field src v.format.sectionTable (v.shBase i))
    (symbols : ∀ tab i, (tab,i) ∈ v.sections.zipIdx → tab.kind = 2 ∨ tab.kind = 11 →
      ∀ j < tab.file.len/v.format.symbol.size,
        v.format.field dst v.format.symbol (tab.file.pos+j*v.format.symbol.size) =
        v.format.field src v.format.symbol (tab.file.pos+j*v.format.symbol.size))
    (skip : ∀ tab i, (tab,i) ∈ v.sections.zipIdx → tab.kind = 2 ∨ tab.kind = 11 →
      ∀ j < tab.file.len/v.format.symbol.size, skipA i j = skipB i j) :
    objectLocationsAt wholeNoteRole v dst limit ro skipA = objectLocationsAt wholeNoteRole v src limit ro skipB := by
  simp only [objectLocationsAt,size]
  congr 1
  apply Array.forIn'_congr rfl rfl
  intro p hp acc
  obtain ⟨tab,i⟩ := p
  have valid : v.sections[i]?.isSome = true := by
    have mem := Array.mem_zipIdx' hp
    simp only [Array.getElem?_eq_getElem mem.1,Option.isSome_some]
  dsimp only
  by_cases ht : tab.kind = 2 ∨ tab.kind = 11
  · have hf := fields i valid
    have eqRows := objectRows_eq (wholeNoteRole && tab.kind == 2) v src dst limit ro i _ _ _ acc _ _
      (skip tab i hp ht) (symbols tab i hp ht) (fun i valid => congrFun (fields i valid) .flags)
    simp only [hf,eqRows]
  · have a : tab.kind ≠ 2 := fun h => ht (.inl h)
    have b : tab.kind ≠ 11 := fun h => ht (.inr h)
    simp [a,b]

theorem structuredObject_eq (src dst : ByteArray) (s t : PathNameSource)
    (view : t.view = s.view)
    (linked : t.linked.map (·.extent) = s.linked.map (·.extent))
    (worlds : t.worlds.map (fun (page,rs) => (page,rs.map PathNameRole.extent)) =
      s.worlds.map (fun (page,rs) => (page,rs.map PathNameRole.extent)))
    (table row : Nat)
    (symbols : ∀ tab, s.view.sections[table]? = some tab →
      s.view.format.field dst s.view.format.symbol (tab.file.pos+row*s.view.format.symbol.size) =
      s.view.format.field src s.view.format.symbol (tab.file.pos+row*s.view.format.symbol.size)) :
    MappedPathSet.structuredObject dst t table row = MappedPathSet.structuredObject src s table row := by
  have link (area : Span) : t.linked.any (fun r => r.extent == area) = s.linked.any (fun r => r.extent == area) := by
    have eq := congrArg (fun (rs : Array Span) => rs.any (· == area)) linked
    simpa only [Array.any_map] using eq
  have all (area : Span) :
      t.worlds.all (fun (_,rs) => rs.any (fun r => r.extent == area)) =
      s.worlds.all (fun (_,rs) => rs.any (fun r => r.extent == area)) := by
    have eq := congrArg (fun (ws : List (Nat × List Span)) => ws.all (fun (_,rs) => rs.any (· == area))) worlds
    simpa only [List.all_map,List.any_map,Function.comp_def,PathNameRole.extent] using eq
  have empty : t.worlds.isEmpty = s.worlds.isEmpty := by
    have eq := congrArg List.isEmpty worlds
    simpa using eq
  unfold MappedPathSet.structuredObject
  simp only [view]
  cases tab : s.view.sections[table]? with
  | none => rfl
  | some sec => simp only [symbols sec tab,link,all,empty]

theorem field_in_frame (src : ByteArray) (ws : Words) (f : Format) (schema : Schema)
    (area : Span) (base : Nat) (keep : physical src ws area)
    (lo : area.pos ≤ base) (hi : base+schema.size ≤ area.pos+area.len) :
    f.field (emit src ws) schema base = f.field src schema base := by
  funext key
  have bounds := schema.locate_bounds base key
  unfold Format.field
  exact area.read_congr (emit_read keep (by simp)) (keep.2 area (by simp)).1 (emit_size ..) f _ _
    (by omega) (by omega)

structure ObjectMetaFrame (src : ByteArray) (ws : Words) (v : View) : Prop where
  headers : physical src ws v.sht
  rowsFit : v.sections.size*v.format.sectionTable.size ≤ v.sht.len
  symbols : ∀ tab i, (tab,i) ∈ v.sections.zipIdx → tab.kind = 2 ∨ tab.kind = 11 → physical src ws tab.file

theorem ObjectMetaFrame.fields (h : ObjectMetaFrame src ws v) (i : Nat)
    (valid : v.sections[i]?.isSome = true) :
    v.format.field (emit src ws) v.format.sectionTable (v.shBase i) =
    v.format.field src v.format.sectionTable (v.shBase i) := by
  have lt : i < v.sections.size := by simpa using valid
  have bound := Nat.mul_le_mul_right v.format.sectionTable.size (Nat.succ_le_of_lt lt)
  simp only [Nat.succ_mul] at bound
  exact field_in_frame src ws _ _ _ _ h.headers (by simp [View.shBase]) (by
    dsimp [View.shBase]; have := h.rowsFit; omega)

theorem ObjectMetaFrame.symbolFields (h : ObjectMetaFrame src ws v) (tab : ClassView.Section) (i : Nat)
    (member : (tab,i) ∈ v.sections.zipIdx) (kind : tab.kind = 2 ∨ tab.kind = 11)
    (j : Nat) (inside : j < tab.file.len/v.format.symbol.size) :
    v.format.field (emit src ws) v.format.symbol (tab.file.pos+j*v.format.symbol.size) =
    v.format.field src v.format.symbol (tab.file.pos+j*v.format.symbol.size) := by
  have bound := Nat.le_trans (Nat.mul_le_mul_right v.format.symbol.size (Nat.succ_le_of_lt inside))
    (Nat.div_mul_le_self tab.file.len v.format.symbol.size)
  simp only [Nat.succ_mul] at bound
  exact field_in_frame src ws _ _ _ _ (h.symbols tab i member kind) (by omega) (by omega)

theorem structuredObjects_eq (src dst : ByteArray) (s t : PathNameSource)
    (view : t.view = s.view)
    (skip : ∀ tab i, (tab,i) ∈ s.view.sections.zipIdx → tab.kind = 2 ∨ tab.kind = 11 →
      ∀ j < tab.file.len/s.view.format.symbol.size,
        MappedPathSet.structuredObject dst t i j = MappedPathSet.structuredObject src s i j) :
    MappedPathSet.structuredObjects dst t = MappedPathSet.structuredObjects src s := by
  simp only [MappedPathSet.structuredObjects,view]
  congr 1
  apply Array.forIn'_congr rfl rfl
  intro p hp acc
  obtain ⟨tab,i⟩ := p
  dsimp only
  split <;> rename_i kind
  · congr 1
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    apply List.forIn'_congr rfl rfl
    intro j hj acc
    dsimp only
    rw [skip tab i hp (by simpa using kind) j (by simpa using hj)]
  · rfl

abbrev ObjectKey := Span × List LoadPages × Nat × Except String Nat
def objectKey (r : PathNameRole) : ObjectKey :=
  (r.extent,r.layers,r.symbols.foldl (fun n names => max n names.size) 0,
    dynamicValue r.rows 6 "ambiguous object symbols" "missing object symbols")

theorem runtimeObjects_eq (src : ByteArray) (ws : Words) (s t : PathNameSource)
    (r q : PathNameRole) (view : t.view = s.view) (same : objectKey q = objectKey r)
    (frame : ∀ addr,
      dynamicValue r.rows 6 "ambiguous object symbols" "missing object symbols" = .ok addr →
      VirtualFrame src ws s.view r.layers addr
        ((r.symbols.foldl (fun n names => max n names.size) 0)*s.view.format.symbol.size)) :
    MappedPathSet.runtimeObjects (emit src ws) t q = MappedPathSet.runtimeObjects src s r := by
  have layers := congrArg (fun k => k.2.1) same
  have count := congrArg (fun k => k.2.2.1) same
  have coord := congrArg (fun k => k.2.2.2) same
  dsimp only [objectKey] at layers count coord
  simp only [MappedPathSet.runtimeObjects,view,layers,count,coord]
  by_cases zero : r.symbols.foldl (fun n names => max n names.size) 0 == 0
  · simp only [zero,if_true]
  · simp only [zero]
    cases ha : dynamicValue r.rows 6 "ambiguous object symbols" "missing object symbols" with
    | error => rfl
    | ok addr => simp only [bind,Except.bind]; rw [virtual_eq (frame addr ha)]
