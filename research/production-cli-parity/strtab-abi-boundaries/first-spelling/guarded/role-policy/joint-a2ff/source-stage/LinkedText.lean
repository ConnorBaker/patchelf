import ActivePairs
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder
namespace FirstStage

structure Links {t : ElfFile} (names dyn pool : Backed t) : Prop where
  namesFound : (electedView t).sections[(electedView t).names]? = some names.record
  namesKind : names.record.kind = 3
  namedDynamic : NameFind names ".dynamic" dyn.record
  namedPool : NameFind names ".dynstr" pool.record
  dynamicKind : dyn.record.kind = 6
  poolKind : pool.record.kind = 3
  linkedPool : (electedView t).sections[dyn.record.link]? = some pool.record
  whole : dyn.record.file.len % little.dynamic.size = 0

theorem walking (xs : List DynEntry) (m : Bool) (sz : UInt64)
    (noZero : ∀ d ∈ xs, d.tag.encodeU64.toNat ≠ 0) :
    ∀ r ∈ wirePrefix xs m sz, r.tag.encodeU64.toNat ≠ 0 := by
  intro r hr
  simp only [wirePrefix,Array.mem_push,List.mem_toArray,List.mem_map] at hr
  rcases hr with ⟨d,hd,rfl⟩ | rfl
  · simpa using noZero d hd
  · cases m <;> decide

theorem linkedText (page : Option Nat) (src : ByteArray) (e edited : ElfFile)
    (ready : Direct src e edited) (fixed : PoolGrowth.extend? e edited = none)
    (xs : List DynEntry) (mode : Bool) (z : UInt64) (spelling : StringTable) (path : ByteArray)
    (old : ∀ d ∈ xs, d.tag.encodeU64.toNat ≠ 0 ∧ stringRefTag d.tag.encodeU64.toNat = false)
    (atOne : spelling.lookup 1 = some path) :
    let b := placed src e edited
    let t := syncDtStrszInFile b
    ∀ (names dyn pool : Backed t), Links names dyn pool →
    b.dynstrIdx = some pool.i.val → b.dynamicIdx = some dyn.i.val →
    edited.contentAt (some pool.i.val) = some (.strtab spelling) →
    edited.contentAt (some dyn.i.val) = some (.dynamic (listed xs mode z)) →
    xs.length + 1 < dyn.record.file.len/little.dynamic.size →
    let out := encodeEditWith page e edited (some src)
    view out = .ok (electedView t) ∧ (electedView t).dynamicStrings out = .ok #[(pathCode mode,path)] := by
  intro b t names dyn pool h pi dj pc dc room out
  let sz := spelling.bytes.size.toUInt64
  let a := wirePrefix xs mode sz
  obtain ⟨pbytes,dbytes⟩ := normalized src e edited fixed _ _ _ _ pc dc pi dj pool.i.isLt dyn.i.isLt
  change pool.bytes = spelling.bytes at pbytes
  change dyn.bytes = writeArray DynEntry.write (syncDtStrsz (listed xs mode z) sz) at dbytes
  rw [sync_listed] at dbytes
  obtain ⟨words,stop⟩ := full_pairs a z
  change (rowWords little (writeArray DynEntry.write (a.push ⟨.null,z⟩)) a.size).1 = 0 at stop
  have live (i : Nat) (hi : i < a.size) : (rowWords little dyn.bytes i).1 ≠ 0 := by
    rw [dbytes,array_pair _ i (by simpa using Nat.lt_succ_of_lt hi)]
    change ((a.push ⟨.null,z⟩)[i]'_).tag.encodeU64.toNat ≠ 0
    rw [Array.getElem_push_lt hi]
    exact walking xs mode sz (fun d hd => (old d hd).1) _ (Array.getElem_mem hi)
  have fit : a.size < dyn.record.file.len/little.dynamic.size := by simpa [a,wirePrefix] using room
  have result := linked page src e edited ready names dyn pool a.size h.namesFound h.namesKind
    h.namedDynamic h.namedPool h.dynamicKind h.poolKind h.linkedPool h.whole fit live (dbytes ▸ stop)
  refine ⟨result.1,result.2.trans ?_⟩
  change refStrings pool.bytes (Array.ofFn fun i : Fin a.size => rowWords little dyn.bytes i) = _
  rw [dbytes,words,pbytes]
  exact prefix_meaning xs mode sz spelling path (fun d hd => (old d hd).2) atOne

end FirstStage
#print axioms FirstStage.linkedText
