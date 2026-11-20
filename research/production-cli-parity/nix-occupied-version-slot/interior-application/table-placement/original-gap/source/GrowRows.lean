import Patchelf.CLI
open Patchelf.Elf Patchelf.CLI
namespace GrowRows

def sourceReads (src : ByteArray) (e : ElfFile) (i : Nat) (old : Section) :=
  e.phdrs.zipIdx.toList.flatMap fun x =>
    if x.1.type == Layout.PhType.PT_DYNAMIC && x.1.offset == old.offset && x.1.vaddr == old.addr then
      dynamicSizeReaders src e i x.2 else []

theorem retains_of_noReads (src out : ByteArray) (e edited : ElfFile)
    (i : Nat) (old : Section) (idx : e.dynamicIdx = some i) (row : e.sections[i]? = some old)
    (clear : sourceReads src e i old = []) :
    retainsDynamicSizeBytes src out e edited = true := by
  have empty : (sourceReads src e i old).isEmpty = true := by rw [clear]; rfl
  cases get : edited.sections[i]? with
  | none => simp [retainsDynamicSizeBytes,idx,row,get]
  | some sec =>
    by_cases size : sec.encodedSize ≤ old.encodedSize
    · simp [retainsDynamicSizeBytes,idx,row,get,size]
    · simp [retainsDynamicSizeBytes,idx,row,get,size]
      split
      · rfl
      · exact False.elim ((by assumption : ¬ (sourceReads src e i old).isEmpty = true) empty)

abbrev pathRows (e : ElfFile) := (e.dynamic.getD #[]).filter (·.isRpathish)

def selected (src : ByteArray) (e : ElfFile) (v : ValidElfFile) (r : DynEntry) (path : ByteArray) :=
  exclusiveSlotAt? src e v r none (some path)

structure Source (src : ByteArray) (e : ElfFile) (path : ByteArray) where
  v : ValidElfFile
  row : DynEntry
  old : ByteArray
  i : Nat
  area : Section
  adapted : Adapter.ofElfFile e = .ok v
  dynamic : v.dynamic.isSome = true
  normal : (e.dynstr.any (·.bytes.isEmpty) ||
    (e.dynamic.getD #[]).any (fun r => r.tag == .strsz && r.value == 0)) = false
  pool : requirePathPool src e = .ok ()
  defs : e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false
  sole : pathRows e = #[row]
  spelling : (e.dynstr.bind (·.lookup row.value.toNat)) = some old
  grow : old.size < path.size
  room : ((selected src e v row path).bind Prod.snd).all (fun s => s.stop < path.size) = true
  idx : e.dynamicIdx = some i
  areaRead : e.sections[i]? = some area
  clear : sourceReads src e i area = []

def Source.edited (h : Source src e path) (force : Bool) : ElfFile :=
  Adapter.toElfFile e (replacePathAt h.v force path ((selected src e h.v h.row path).map Prod.fst))

private theorem realized (h : Source src e path) (force : Bool) :
    realizePathSlot src h.v force path (selected src e h.v h.row path) =
      .inr (replacePathAt h.v force path ((selected src e h.v h.row path).map Prod.fst)) := by
  have room := h.room
  unfold realizePathSlot
  cases hit : (selected src e h.v h.row path).bind Prod.snd with
  | none => rfl
  | some s =>
    rw [hit] at room
    have small : ¬ path.size ≤ s.stop := Nat.not_le_of_lt (of_decide_eq_true room)
    simp [small]

theorem replace (opts : Options) (h : Source src e path) :
    replacePathRowsBytes opts src e path =
      .ok (.bytes (encodePathEditWith opts src e (h.edited opts.forceRpath) (some src))) := by
  letI : LawfulBEq ByteArray := ClassView.byteArrayLawfulBEq
  have ne : h.old ≠ path := by
    intro eq
    have impossible := h.grow
    rw [eq] at impossible
    exact Nat.lt_irrefl _ impossible
  have ns : (some h.old == some path) = false := by simpa using ne
  have r := realized h opts.forceRpath
  have safe := retains_of_noReads src (encodePathEditWith opts src e (h.edited opts.forceRpath) (some src)) e
    (h.edited opts.forceRpath) h.i h.area h.idx h.areaRead h.clear
  have dyn := h.dynamic
  unfold Source.edited selected at r safe ⊢
  have sole := h.sole
  unfold pathRows at sole
  simp only [replacePathRowsBytes,h.normal,Bool.false_eq_true,↓reduceIte,h.pool,
    bind,Except.bind,pure,Except.pure,sole,Array.getElem?_singleton,
    Option.any_some,h.spelling,ns,Bool.and_false,withVersionPath,h.defs,runDynChoice,h.adapted]
  cases hd : h.v.dynamic with
  | none => simp [hd] at dyn
  | some d => simp [r,safe]

end GrowRows
#print axioms GrowRows.replace
