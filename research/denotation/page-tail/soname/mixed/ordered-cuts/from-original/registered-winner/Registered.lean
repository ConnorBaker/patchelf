import Feasibility
open Patchelf Elf ClassView Encoder Writer CLI MappedPathSet
namespace OriginalField

deriving instance DecidableEq for DynEntry
private theorem unwrap {α ε : Type} {x : Except ε α} (f : ε → String) {a : α} (h : x.mapError f=.ok a) : x=.ok a := by
  cases x <;> simp_all [Except.mapError]
def require (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h:p then .ok ⟨h⟩ else .error why

structure Cut (src raw : ByteArray) where
  parsed : ParsedElf
  parseEq : parse src=.ok parsed
  roles : PathNameSource
  original : pathNameSource src=.ok (some roles)
  reads : List Span
  image : ElfFile
  area : Span
  cut : Nat
  owned : objectProtectionAt src roles (pure [tail src parsed.elf,area])=.ok reads
  stage : separateOrdinaryPool {} src parsed.elf raw false =
    moveOrdinaryPoolUsing src parsed.elf raw (fun _ => finish src parsed.elf reads image) true false
  lanes : ∀ r ∈ (relativeReads area reads).eraseDups, ∀ n<r.len,
    ∃ byte, src[area.pos+(r.pos+n)]?=some byte ∧ (encodeBody image)[area.pos+(r.pos+n)]?=some byte

abbrev TreeEvidence (src raw : ByteArray) (P : ElfFile → Type) :=
  (pe : ParsedElf) → (s : PathNameSource) → (rows rs : Array DynEntry) → (ds : StringTable) →
  (i k d : Nat) → (other : Option Nat) → (area : Span) → (rr : Array DynEntry) → (acc : Nat → Bool) →
  let row : DynEntry := ⟨.runpath,ds.bytes.size.toUInt64⟩
  let edited := dynamicTableImage pe.elf rs (some (ds.appendPathBytes raw).toTable)
  let l := layout pe.elf edited s
  pe.elf.dynamic=some rows → pe.elf.dynstr=some ds → ds.bytes.isEmpty=false →
  editPathRows src pe.elf ds rows i other raw row=.ok rs →
  table l i=some (d,area,i,rr,row) → choose i (rr.eraseIdxIfInBounds i).size acc=some k →
  Except String (P (cutImage l d rr i k row acc))

def withCut (src raw : ByteArray) {P : ElfFile → Type} (take : TreeEvidence src raw P) :
    Except String ((c : Cut src raw) × P c.image) := do
  let ⟨pe, parsed⟩ ← StoredNeeded.marked ((parse src).mapError parseErrorMessage)
  have parsed' : parse src=.ok pe := unwrap _ parsed
  let e := pe.elf
  let ⟨os,read⟩ ← StoredNeeded.marked (pathNameSource src)
  let ⟨s,hs⟩ ← StoredNeeded.stored os
  let old := read.trans (congrArg Except.ok hs)
  let ⟨named⟩ ← require ((e.findIdxByName ResolutionCache.sectionName.toUTF8).isNone=true) "named cache"
  let ⟨rows,ht⟩ ← StoredNeeded.stored e.dynamic
  let ⟨ds,hds⟩ ← StoredNeeded.stored e.dynstr
  let ⟨nz⟩ ← require (ds.bytes.isEmpty=false) "empty pool"
  let ⟨miss⟩ ← require (ds.findOffsetOf raw=none) "stored spelling"
  let sel := ShrinkPath.occurrences rows.zipIdx (·.1.tag.encodeU64.toNat) Prod.snd true
  let ⟨i,hi⟩ ← StoredNeeded.stored sel.1
  have selection : sel=(some i,sel.2) := by rw [←hi]
  let row : DynEntry := ⟨.runpath,ds.bytes.size.toUInt64⟩
  let ⟨rs,update⟩ ← StoredNeeded.marked ((editPathRows src e ds rows i sel.2 raw row).mapError CliError.message)
  have updated : editPathRows src e ds rows i sel.2 raw row=.ok rs := unwrap _ update
  let edited := dynamicTableImage e rs (some (ds.appendPathBytes raw).toTable)
  let l := layout e edited s
  let ⟨(d,area,idx,rr,path),hw⟩ ← StoredNeeded.stored (table l i)
  let ⟨eq⟩ ← require (idx=i ∧ path=row) "elected PATH encoding"
  have elected : table l i=some (d,area,i,rr,row) := by simpa only [eq.1,eq.2] using hw
  let ⟨j,_⟩ ← StoredNeeded.stored (rows.findIdx? (·.tag==.strsz))
  let ⟨oldTable,_⟩ ← StoredNeeded.stored (e.dynamicIdx.bind (fun n => e.sections[n]?))
  let ⟨_⟩ ← require (oldTable.offset.val=area.pos ∧ rows[j]?=some ⟨.strsz,ds.bytes.size.toUInt64⟩) "original STRSZ location or value"
  let ⟨reads,owned⟩ ← StoredNeeded.marked (objectProtectionAt src s (pure [tail src e,area]))
  let protections := (relativeReads area reads).eraseDups
  let keep := rr.eraseIdxIfInBounds i
  let ⟨legal⟩ ← require (j<keep.size) "terminator cut"
  let start := area.pos+(j*16+8)
  let ⟨field⟩ ← require (src.extract start (start+8)=writeU64 ds.bytes.size.toUInt64) "original word"
  have cell := (grid elected).choose_spec.2.2.1
  have length := (grid elected).choose_spec.2.2.2
  have srcBound := (Array.getElem?_eq_some_iff.mp cell).choose
  have extent : keep.size+1=rr.size := by simp [keep,Array.eraseIdxIfInBounds,srcBound];omega
  let acc := agrees src area protections keep row
  let ⟨fit⟩ ← require (area.pos+area.len≤src.size) "original table must be file-backed"
  let ⟨witnessed⟩ ← witness src area protections keep j ds.bytes.size field
  let ⟨k,chosen,kin,accept⟩ := winner i keep.size acc (by omega)
    (List.find?_isSome.mpr ⟨j,List.mem_range.mpr legal,witnessed⟩)
  let image := cutImage l d rr i k row acc
  have geom := cutGrid l d i k rr area row acc elected chosen
  have inside := geom.choose
  have content := geom.choose_spec.1
  have offset := geom.choose_spec.2
  let ⟨clear⟩ ← require (CutRead.laterClear image ⟨d,inside⟩) "later overlapping section"
  have placed := realized src e edited s i k ds.bytes.size d area rr reads l rfl elected owned chosen
  have wire := observed image ⟨d,inside⟩ keep row k src area protections kin content offset clear
    (by rw [length,extent];exact Nat.le_refl _) accept
  let extra ← take pe s rows rs ds i k d sel.2 area rr acc ht hds nz updated elected chosen
  return ⟨⟨pe,parsed',s,old,reads,image,area,k,owned,
    (fresh src raw e rows ds i sel.2 rs named ht hds nz miss selection updated).trans
      (atOriginal _ _ _ _ old _ _ placed),by
    intro r mem n hn
    have c := clipped area reads r mem n hn
    have present := getElem?_pos src (area.pos+(r.pos+n)) (by omega)
    exact ⟨_,present,(wire r mem n hn c).trans present⟩⟩,extra⟩

def fromOriginal (src raw : ByteArray) : Except String (Cut src raw) :=
  (withCut src raw (P:=fun _ => Unit) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .ok ())).map Sigma.fst
end OriginalField
