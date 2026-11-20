import FreshTyped
import FreshPool
import MovedPool
import MovedParse
import PlacedQualify
import SelectedPlacement
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI VersionSupport.MovedPool
namespace Patchelf.Research.FreshPath

def demand (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

def witness (x : Except α β) (msg : String) : Except String {v // x = .ok v} :=
  match x with | .ok v => .ok ⟨v,rfl⟩ | .error _ => .error msg

def needSome (x : Option α) (msg : String) : Except String {v // x = some v} :=
  match x with | some v => .ok ⟨v,rfl⟩ | none => .error msg

def Window (raw : ByteArray) (start len : Nat) (pool : StringTable) (text : ByteArray) : Prop :=
  let table : StringTable := ⟨raw.extract start (start+len)⟩
  table.lookup pool.bytes.size = some text ∧
    ∀ i value, pool.lookup i = some value → table.lookup i = some value

private local instance (a b c d : Nat) : Decidable (IntervalDisjoint a b c d) := by
  unfold IntervalDisjoint; infer_instance

def region (e : ElfFile) (index : Option Nat) :
    Except String {s : Patchelf.Elf.Section // (encodeBody e).extract s.offset.val
      (s.offset.val+s.encodedSize) = s.writeContent} := do
  let ⟨i,_⟩ ← needSome index "missing proposed dynstr"
  let ⟨hi⟩ ← demand (i < e.sections.size) "bad proposed ordinal"
  let s := e.sections[i]
  let ⟨active⟩ ← demand (s.type ≠ Layout.ShType.SHT_NOBITS ∧ s.type ≠ Layout.ShType.SHT_NULL) "proposed table lacks file bytes"
  let ⟨sep⟩ ← demand (∀ j : Fin e.sections.size, i ≠ j.val →
    let other := e.sections[j]
    other.type = Layout.ShType.SHT_NOBITS ∨ other.type = Layout.ShType.SHT_NULL ∨
      IntervalDisjoint other.offset.val (other.offset.val + other.encodedSize)
        s.offset.val (s.offset.val+s.encodedSize)) "another section writes the proposed pool"
  return ⟨s,section_window e i hi active.1 active.2 (fun j hj diff => sep ⟨j,hj⟩ diff)⟩

abbrev Coordinate := Nat × Nat

def slice (raw : ByteArray) (c : Coordinate) := raw.extract c.1 (c.1+c.2)

def refs (pool rows : ByteArray) : Except String PathStrings := do
  pathRoleStrings pool (← (Format.mk true false).rows rows ⟨0,rows.size⟩)

def Role (raw : ByteArray) (pool dyn : Coordinate) (before : PathStrings)
    (text : ByteArray) (force : Bool) : Prop :=
  ∃ after, refs (slice raw pool) (slice raw dyn) = .ok after ∧
    after.withoutPaths = before.withoutPaths ∧
    MappedPathSet.paths after = #[(if force then 15 else 29,some text)]

def parsedRefs (e : ElfFile) : Except String PathStrings := do
  let some pool := e.dynstr | throw "parsed file has no named pool"
  let some rows := e.dynamic | throw "parsed file has no unique DYNAMIC"
  pathRoleStrings pool.bytes (rows.map fun r => (r.tag.encodeU64.toNat,r.value.toNat))

def Reopened (out : ByteArray) (before : PathStrings) (text : ByteArray) (force : Bool) : Prop :=
  ∃ parsed : ParsedElf, parse out = .ok parsed ∧
    ∃ after, parsedRefs parsed.elf = .ok after ∧ after.withoutPaths = before.withoutPaths ∧
      MappedPathSet.paths after = #[(if force then 15 else 29,some text)]

/-- Both resources refer to proposed section payloads before serialization. -/
def window (e : ElfFile) (pool : StringTable) (before : PathStrings) (text : ByteArray) (force : Bool)
    (clean : StringTable.NoNullBytes text) :
    Except String {c : Coordinate × Coordinate //
      Window (encodeBody e) c.1.1 c.1.2 pool text ∧ Role (encodeBody e) c.1 c.2 before text force ∧
      Reopened (encodeBody e) before text force} := do
  let ⟨parsed,ident,reopen⟩ ← VersionSupport.MovedParse.qualified e
  let ⟨result,observed⟩ ← witness (parsedRefs e) "proposed parsed role"
  let ⟨retained⟩ ← demand (result.withoutPaths = before.withoutPaths ∧
    MappedPathSet.paths result = #[(if force then 15 else 29,some text)]) "proposed parsed reference disagreement"
  let ⟨s,span⟩ ← region e e.dynstrIdx
  let ⟨dyn,dt⟩ ← region e e.dynamicIdx
  let ⟨_numeric⟩ ← demand (e.dynstrIdx = some dyn.link.toNat) "wrong proposed sh_link"
  let ⟨after,read⟩ ← witness (refs s.writeContent dyn.writeContent) "unreadable proposed role"
  let ⟨ordered⟩ ← demand (after.withoutPaths = before.withoutPaths ∧
    MappedPathSet.paths after = #[(if force then 15 else 29,some text)]) "proposed dynamic references disagree"
  let ⟨code⟩ ← demand (s.writeContent = (pool.appendPathBytes text).bytes) "proposed pool contents differ"
  return ⟨((s.offset.val,s.encodedSize),(dyn.offset.val,dyn.encodedSize)),by
    constructor
    · unfold Window
      dsimp only
      rw [span,code]
      exact ⟨append_new pool text clean,fun _ _ => append_old pool text⟩
    · exact ⟨⟨after,by simpa only [slice,span,dt] using read,ordered⟩,
        ⟨parsed,reopen,result,ident ▸ observed,retained⟩⟩⟩

def original (src : ByteArray) (text : String) (opts : Options) :
    Except String {e : ParsedElf // parse src = .ok e ∧
      ∃ out pc dc pool before, e.elf.dynstr = some pool ∧
        replacePathRowsBytes opts src e.elf text.toUTF8 = .ok (.bytes out) ∧
        Window out pc.1 pc.2 pool text.toUTF8 ∧
        (∃ sc ∈ e.elf.sections, e.elf.dynamicIdx.bind (e.elf.sections[·]?) = some sc ∧
          refs pool.bytes (slice src (sc.offset.val,sc.encodedSize)) = .ok before) ∧
        Role out pc dc before text.toUTF8 opts.forceRpath ∧ Reopened out before text.toUTF8 opts.forceRpath ∧
        MappedWire.Paired src out before text.toUTF8 opts.forceRpath ∧
        (∀ st : FlagFileState, st.bytes = src → st.parsed = e → st.notes = none →
          flagPathResult opts st text.toUTF8 = .ok (.bytes out))} := do
  let ⟨pe,parsed⟩ ← witness (parse src) "original parse"
  let e := pe.elf
  let ⟨v,typed⟩ ← witness (Adapter.ofElfFile e) "original adapter"
  let ⟨dyn,dynamic⟩ ← needSome v.dynamic "original typed DYNAMIC"
  let ⟨physical,table⟩ ← needSome e.dynstr "original dynstr"
  let h : v.dynamic.isSome := by simp [dynamic]
  let path := text.toUTF8
  let ⟨clean⟩ ← demand (StringTable.NoNullBytes path) "embedded NUL"
  let ⟨nonempty⟩ ← demand (v.dynstr.size ≠ 0) "original empty pool"
  let ⟨excl⟩ ← demand ((exclusivePath? src e v).isNone = true) "exclusive source spelling"
  let ⟨newName⟩ ← demand ((v.dynstr.findOffsetOf path).isNone = true) "existing spelling"
  let ⟨_,pool⟩ ← witness (requirePathPool src e) "original owner"
  let ⟨first⟩ ← demand (e.dynstr.any (·.bytes.isEmpty) = false ∧
    (e.dynamic.getD #[]).any (fun r => r.tag == .strsz && r.value == 0) = false) "first path"
  let rs := (e.dynamic.getD #[]).filter (·.isRpathish)
  let ⟨row,rowAt⟩ ← needSome rs[0]? "no original path"
  let ⟨one⟩ ← demand (rs.size = 1) "multiple paths"
  let ⟨changed⟩ ← demand (((e.dynstr.bind (·.lookup row.value.toNat)) == some path) = false) "same path"
  let ⟨notMany⟩ ← demand (¬ (e.dynamic.getD #[]).countP (·.isRpathish) > 1) "ordinary multi-path dispatch"
  let ⟨noDefs⟩ ← demand (e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false) "definition family"
  let ⟨i,di⟩ ← needSome e.dynamicIdx "original DYNAMIC index"
  let ⟨sec,originalSection⟩ ← needSome e.sections[i]? "original DYNAMIC section"
  let ⟨before,old⟩ ← witness (refs physical.bytes (slice src (sec.offset.val,sec.encodedSize))) "original declarations"
  let ⟨clear⟩ ← demand ((sizeOwners src e i sec).isEmpty = true) "DYNAMIC size consumer"
  let edited := Adapter.toElfFile e (modifyRPath v opts.forceRpath .set text h)
  let ⟨_,newSec⟩ ← needSome edited.sections[i]? "proposed DYNAMIC section"
  let placed := planned opts.pageSize src e edited (selected opts.pageSize src e edited)
  let ⟨coordinates,windows,references,target⟩ ← window placed physical before path opts.forceRpath clean
  let ⟨mapped⟩ ← MappedWire.capturePair src placed before path opts.forceRpath
  return ⟨pe,parsed,by
    have pick := append_selected (definitions := none) (force := opts.forceRpath) nonempty
      (Option.isNone_iff_eq_none.mp excl) (Option.isNone_iff_eq_none.mp newName) h
    have single : rs = #[row] := by
      apply Array.ext (by simpa using one)
      intro j hj _
      have : j = 0 := by omega
      subst j
      simpa using (getElem?_eq_some_iff.mp rowAt).2
    have rows := single_fresh (opts := opts) pool first.1 first.2 single changed noDefs
    have run := run_dyn_unread opts src e "setRpath" (fun x hx => replacePathBytes src e x opts.forceRpath path hx none)
      typed dynamic edited (congrArg (Adapter.toElfFile e) pick) di originalSection newSec clear
    have eq := selected_bytes opts.pageSize src e edited
    have os : ∃ sc ∈ pe.elf.sections, pe.elf.dynamicIdx.bind (pe.elf.sections[·]?) = some sc ∧
        refs physical.bytes (slice src (sc.offset.val,sc.encodedSize)) = .ok before := by
      refine ⟨sec,Array.mem_of_getElem? originalSection,?_,old⟩
      change e.dynamicIdx.bind (e.sections[·]?) = some sec
      simp [di,originalSection]
    have flag (st : FlagFileState) (bs : st.bytes = src) (pe' : st.parsed = pe) (nt : st.notes = none) :
        flagPathResult opts st text.toUTF8 = .ok (.bytes (encodeEditWith opts.pageSize e edited (some src))) := by
      simp only [flagPathResult,nt,pe',bs]
      exact (if_neg notMany).trans (rows.trans run)
    exact ⟨_,coordinates.1,coordinates.2,_,_,table,rows.trans run,eq ▸ windows,os,eq ▸ references,
      eq ▸ target,eq ▸ mapped,flag⟩⟩
end Patchelf.Research.FreshPath
