import PhysicalOwners
import ObjectReads
import ObjectReadFrame
import Patchelf.Elf.SourceInsertion.Frame
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases
namespace ErasedObjects
private abbrev PField := ResolutionCache.Projection.field
private abbrev win := ResolutionCache.Projection.window
private def require (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then return ⟨h⟩ else throw why

private def rank (n i : Nat) := if i = n then 0 else if n < i then i-1 else i

private def directory (v : View) (n : Nat) :=
  (v.sections.eraseIdxIfInBounds n).map fun s => {s with link := rank n s.link}

private def symbolRow (src : ByteArray) (old : View) (n base : Nat) : ByteArray := Id.run do
  let f := old.format
  let bytes := (Span.mk base f.symbol.size).bytes src
  let idx := f.field bytes f.symbol 0 .link
  if idx=0 || idx≥0xff00 || idx≥old.sections.size || idx<n then return bytes
  let row := Encoder.splice bytes 6 (Writer.writeU16 (rank n idx).toUInt16)
  if idx=n && f.field bytes f.symbol 0 .info % 16=3 then return Encoder.splice row 8 (Writer.writeU64 0)
  return row

private def programRow (g : Geometry) (i : Nat) :=
  let row := g.phdrs[i]!
  if Reader.readU32 row 0 = 6 then
    let size := Writer.writeU64 (g.phdrs.size*56).toUInt64
    Encoder.splice (Encoder.splice (Encoder.splice row 32 size) 40 size) 24 (Writer.writeU64 (Reader.readU64 row 16))
  else row

private def scalar (src : ByteArray) (old : View) (n : Nat) (schema : Schema) (base : Nat) :=
  let f := old.format
  if schema == f.symbol then f.field (symbolRow src old n base) schema 0 else
    let original := if base < old.shBase n then base else base+f.sectionTable.size
    f.field src schema original

private theorem row_eq (ok : Licensed src ws []) (f : Format) (schema : Schema) (base : Nat)
    (fit : base+schema.size ≤ src.size) (copy : win src ws ⟨base,schema.size⟩ = row) :
    f.field (emit src ws) schema base = f.field row schema 0 := by
  funext k
  rw [←f.field_bytes _ _ _ (by simpa using fit),ResolutionCache.Projection.window_eq ok]
  exact congrArg (fun b => f.field b schema 0 k) copy

private def inside (src : ByteArray) (ws : Words) (schema : Schema) (base : Nat) (record : ByteArray) :=
  base+schema.size≤src.size ∧ win src ws ⟨base,schema.size⟩ = record

private instance : Decidable (inside src ws s i b) := by unfold inside; infer_instance
deriving instance DecidableEq for Slot, ClassView.Section
deriving instance ReflBEq, LawfulBEq for Slot

private abbrev layout (a : Ready src e) :=
  Fields.Objects.nominal a.v src.size (scalar src a.old a.n)

private def roster (a : Ready src e) :
    Except String (PLift (objectLocations a.v (emit src a.x.val) = layout a)) := do
  let v := a.v
  let f := v.format
  let μ := scalar src a.old a.n
  let ⟨form⟩ ← require (f=a.old.format ∧ f.wide=true ∧ f.msb=false ∧
      v.sht.pos=a.old.sht.pos ∧ v.sections=directory a.old a.n) "cache erasure changed surviving section descriptors"
  let ⟨sects⟩ ← require (∀ i ∈ List.range v.sections.size, ∀ k ∈ [Slot.entrySize,.flags],
    PField src a.x.val f f.sectionTable (v.shBase i) k = μ f.sectionTable (v.shBase i) k) "surviving section header changed"
  let ⟨syms⟩ ← require (∀ t ∈ v.sections.toList, t.kind=2 ∨ t.kind=11 →
    ∀ j ∈ List.range (t.file.len/f.symbol.size),
      let base := t.file.pos+j*f.symbol.size
      inside src a.x.val f.symbol base (symbolRow src a.old a.n base)) "surviving symbol record changed"
  return ⟨by
    rw [←Fields.Objects.actual,emit_size]
    apply Fields.Objects.objectLocations_eq false v _ _ _ _ _ _ _
    · intro i hi k hk
      exact (ResolutionCache.Projection.field_eq a.valid ..).trans
        (sects i (List.mem_range.mpr (by simpa using hi)) k hk)
    · intro t i hi kind j bound
      have mem := Array.mem_zipIdx' hi
      have c := syms t (Array.mem_toList_iff.mpr (mem.2 ▸ Array.getElem_mem mem.1)) kind j (List.mem_range.mpr bound)
      have eq := row_eq a.valid f f.symbol _ c.1 c.2
      change _ = scalar src a.old a.n f.symbol _
      simpa only [scalar,←form.1,beq_self_eq_true,ite_true] using eq
    · intros; rfl⟩


private def sourceProgram (v : View) (g : Geometry) (i : Nat) :=
  v.format.field (programRow g i) v.format.program 0

private def originalView (old : View) (g : Geometry) (n : Nat) : View :=
  let f := old.format
  let sections := directory old n
  let segments := (Array.range g.phdrs.size).map fun i =>
    let p := sourceProgram old g i
    let loc := f.program.locate .flags (old.phBase i)
    Segment.mk (p .kind) ⟨p .offset,p .fileSize⟩ (p .flags) (loc.pos+f.digit loc.len 0)
  {old with
    sections := sections
    segments := segments
    names := rank n old.names
    pht := ⟨old.pht.pos,g.phdrs.size*f.program.size⟩
    sht := ⟨old.sht.pos,sections.size*f.sectionTable.size⟩}

deriving instance DecidableEq for Segment, View, PackageObjectReads

private def describe (src : ByteArray) (v : View) (roster : List ObjectLocation) (ids : List ObjectId)
    (program : Nat → Slot → Nat) : Except String PackageObjectReads := do
  let objects ← ids.mapM fun id => do
    let some obj := roster.find? (fun o => (o.table,o.symbol) == id) | throw "missing enrolled symbol occurrence"
    need (obj.file.all (·.within src.size)) "enrolled object outside file"
    return obj
  let worlds ← activeWorlds v program .both
  let mapped ← worlds.mapM fun (w : Nat × List (List LoadPages × Nat)) => do
    let (page,roles) := w
    return (page,← roles.mapM fun (q : List LoadPages × Nat) => do
      objects.mapM fun o => v.runtimeOrigin (some q.1) src o.memory.pos o.memory.len)
  return ⟨objects.map (·.file),mapped⟩


def fromOriginal (a : Ready src e) (ids : List ObjectId) (old : PackageObjectReads) :
    Except String {post : PackageObjectReads // packageObjectReads (emit src a.x.val) ids = .ok post ∧
      post.meaning (emit src a.x.val) = old.meaning src} := do
  let v := originalView a.old a.g a.n
  let ⟨same⟩ ← require (a.v = v) "erasure differs from original section and program placement"
  let ⟨rs⟩ ← roster a
  let f := v.format
  let program := sourceProgram a.old a.g
  let ⟨ph⟩ ← require (∀ i ∈ List.range v.segments.size, inside src a.x.val f.program (v.phBase i) (programRow a.g i))
    "surviving program record changed"
  let ⟨objects,found⟩ ← marked (Fields.Objects.nominal v src.size (scalar src a.old a.n))
  let ⟨predicted,expected⟩ ← marked (describe src v objects ids program)
  let ⟨locations⟩ ← require (predicted=old) "erasure changes an enrolled object location"
  let ⟨held⟩ ← require (Licensed src a.x.val old.frame) "erasure changes enrolled bytes"
  return ⟨old,by
    have viewRead := a.realize.2.1.trans (congrArg Except.ok same)
    unfold layout at rs
    rw [same] at rs
    have rows := rs.trans found
    have programs : (List.range v.segments.size).map (fun i => f.field (emit src a.x.val) f.program (v.phBase i)) =
        (List.range v.segments.size).map program :=
      List.map_congr_left fun i hi => row_eq a.valid f f.program _ (ph i hi).1 (ph i hi).2
    have worlds : activeWorlds v (fun i => f.field (emit src a.x.val) f.program (v.phBase i)) .both =
        activeWorlds v program .both := by simp only [activeWorlds,phtWorlds,programs]
    dsimp only [f] at worlds
    have origin (ls a' n) : v.runtimeOrigin (some ls) (emit src a.x.val) a' n = v.runtimeOrigin (some ls) src a' n := by
      simp only [View.runtimeOrigin,emit_size]
      split <;> rfl
    simpa only [packageObjectReads,describe,viewRead,rows,emit_size,worlds,origin,bind,Except.bind] using
      expected.trans (congrArg Except.ok locations),PackageWatch.meaning_eq old held⟩
end ErasedObjects
#print axioms ErasedObjects.fromOriginal
