import ObjectSupport
import NoteMemoryView
open Patchelf Elf ClassView StoredNeeded MappedPathSet VersionSupport
namespace NonemptyObjects
private theorem segment (h : PayloadFrame src ws v ls area) (hab : (a,b) ∈ pieces ls area)
    (hf : initialByte ls a = .file off) (hi : j ≤ min (b-a) (src.size-off)) :
    (emit src ws).extract (off+i) (off+j) = src.extract (off+i) (off+j) := by
  let n := min (b-a) (src.size-off)
  by_cases empty : n = 0
  · have z : j = 0 := by omega
    subst j
    simp only [Nat.add_zero,ByteArray.extract_add_left]
  have hx : (⟨off,n⟩ : Span) ∈ (pieces ls area).filterMap (cell src.size ls) :=
    List.mem_filterMap.mpr ⟨(a,b),hab,by simp [cell,hf,n,show min (b-a) (src.size-off) ≠ 0 from empty]⟩
  have eq := congrArg (fun bs : ByteArray => bs.extract i j) (emit_read (s := ⟨off,n⟩) (h _ hx) (by simp))
  change ((emit src ws).extract off (off+n)).extract i j = (src.extract off (off+n)).extract i j at eq
  simpa only [ByteArray.extract_extract,Nat.min_eq_left (show off+j ≤ off+n by omega)] using eq

theorem objectPayload_eq (page : Nat) (h : PayloadFrame src ws v layers area) :
    objectPayload v (emit src ws) layers area page = objectPayload v src layers area page := by
  unfold objectPayload
  simp only [emit_size]
  apply congrArg (Bind.bind (need _ _))
  funext u
  cases hp : layers.reverse.find? (fun p => p.fileVA.overlaps area || p.zeroVA.overlaps area)
  case' some page =>
    apply ite_congr rfl (fun _ => rfl)
    intro _
  all_goals
    apply congrArg (fun m : Except String (Std.ExtHashMap Nat ByteArray) => m >>= fun r => pure (area.len,r))
    apply List.forIn'_congr (as := pieces layers area) rfl rfl
    intro p member acc
    rcases p with ⟨a,b⟩
    dsimp only
    apply ite_congr rfl (fun _ => rfl)
    intro _
    cases hs : initialByte layers a with
    | missing => rfl
    | zero => rfl
    | file off =>
      apply congrArg (Bind.bind (need _ _))
      funext _
      apply congrArg (fun m : Except String (Std.ExtHashMap Nat ByteArray) => m >>= fun r => pure (ForInStep.yield r))
      apply congrArg (forIn _ acc)
      funext k m
      dsimp only
      rw [segment (i := max (a-area.pos) (k*4096)-(a-area.pos))
        (j := min (a-area.pos+min (b-a) (src.size-off)) (k*4096+4096)-(a-area.pos)) h member hs (by omega)]


abbrev rowResource (src : ByteArray) (ws : Words) (schema : Schema) (base : Nat) :=
  Licensed src ws (DormantFrame.slots.map (schema.locate · base))

private theorem fieldEq (f : Format) (live : rowResource src ws schema base) :
    f.field (emit src ws) schema base = f.field src schema base := by
  funext k
  have mem : k ∈ DormantFrame.slots := by cases k <;> simp [DormantFrame.slots]
  exact DormantFrame.read_licensed src ws _ live _ (List.mem_map.mpr ⟨k,mem,rfl⟩) _

structure Metadata (src : ByteArray) (ws : Words) (s : PathNameSource) : Prop where
  headers : ∀ i, s.view.sections[i]?.isSome = true → rowResource src ws s.view.format.sectionTable (s.view.shBase i)
  symbols : ∀ tab i, (tab,i) ∈ s.view.sections.zipIdx → tab.kind = 2 ∨ tab.kind = 11 →
    ∀ j < tab.file.len/s.view.format.symbol.size, rowResource src ws s.view.format.symbol (tab.file.pos+j*s.view.format.symbol.size)
def objectWorldKeys (s : PathNameSource) := s.worlds.map fun (page,rs) => (page,rs.map objectKey)

theorem objectWorldExtents (s t : PathNameSource) (h : objectWorldKeys t = objectWorldKeys s) :
    t.worlds.map (fun (page,rs) => (page,rs.map PathNameRole.extent)) =
      s.worlds.map (fun (page,rs) => (page,rs.map PathNameRole.extent)) := by
  have eq := congrArg (List.map (fun (p : Nat × List ObjectKey) => (p.1,p.2.map (·.1)))) h
  simpa [objectWorldKeys,List.map_map,Function.comp_def,objectKey] using eq

theorem objectLocations (s t : PathNameSource) (view : t.view = s.view)
    (links : t.linked.map (·.extent) = s.linked.map (·.extent)) (worlds : objectWorldKeys t = objectWorldKeys s)
    (resources : Metadata src ws s) :
    pathObjects (emit src ws) t = pathObjects src s ∧ structuredObjects (emit src ws) t = structuredObjects src s := by
  have extents := objectWorldExtents s t worlds
  have skip (tab : ClassView.Section) (i : Nat) (hp : (tab,i) ∈ s.view.sections.zipIdx)
      (kind : tab.kind = 2 ∨ tab.kind = 11) (j : Nat) (hj : j < tab.file.len/s.view.format.symbol.size) :
      structuredObject (emit src ws) t i j = structuredObject src s i j := by
    apply structuredObject_eq src (emit src ws) s t view links extents i j
    intro selected found
    obtain ⟨bound,entry⟩ := Array.mem_zipIdx' hp
    rw [Array.getElem?_eq_getElem bound] at found
    have eq := (Option.some.inj found).symm.trans entry.symm
    subst selected
    exact fieldEq _ (resources.symbols tab i hp kind j hj)
  have h := objectLocations_eq true s.view src (emit src ws) (emit_size ..) (256^s.view.format.word) false
    (structuredObject (emit src ws) t) (structuredObject src s)
    (fun i hi => fieldEq _ (resources.headers i hi)) (fun t i ht hk j hj => fieldEq _ (resources.symbols t i ht hk j hj)) skip
  refine ⟨?_,structuredObjects_eq src (emit src ws) s t view skip⟩
  simp only [pathObjects,view,h]

theorem mapM_keys (xs ys : List α) (key : α → κ) (f g : α → Except String β)
    (keys : ys.map key = xs.map key)
    (agree : ∀ x ∈ xs, ∀ y ∈ ys, key y = key x → f y = g x) :
    ys.mapM f = xs.mapM g := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at keys
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at keys
      simp only [List.mapM_cons,agree x (by simp) y (by simp) keys.1,
        ih ys keys.2 (fun a ha b hb eq => agree a (by simp [ha]) b (by simp [hb]) eq)]

end NonemptyObjects
