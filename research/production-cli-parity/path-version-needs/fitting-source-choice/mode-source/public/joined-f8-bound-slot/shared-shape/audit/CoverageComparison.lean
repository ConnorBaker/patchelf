import ModeValidator
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
open Patchelf.Research.Soname
namespace OriginalComparison.ModeImage
open OriginalComparison.ModeValidity
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def qualifyBefore (src : ByteArray) (ws : Words) (h : ElfHeader)
    (di pi lo width n : Nat) (text : ByteArray) (force : Bool) :
    Except String (PLift (Bridge src ws h di pi lo n text force)) := do
  let ⟨db⟩ ← Patchelf.Research.Soname.demand (di < (rows src h).size) "DYNAMIC section index"
  let ⟨pb⟩ ← Patchelf.Research.Soname.demand (pi < (rows src h).size) "string section index"
  let d := (rows src h)[di]
  let p := (rows src h)[pi]
  let area := field p
  let ⟨distinct⟩ ← Patchelf.Research.Soname.demand (di ≠ pi) "shared DYNAMIC and string section"
  let ⟨dk⟩ ← Patchelf.Research.Soname.demand (d.type = Layout.ShType.SHT_DYNAMIC) "DYNAMIC section kind"
  let ⟨pk⟩ ← Patchelf.Research.Soname.demand (p.type = Layout.ShType.SHT_STRTAB) "string section kind"
  let ⟨valid⟩ ← Patchelf.Research.Soname.demand (Licensed src ws []) "inconsistent planned writes"
  let ⟨coverage⟩ ← Patchelf.Research.Soname.demand (∀ k : Fin (rows src h).size, (rows src h)[k.val].type ≠ Layout.ShType.SHT_NOBITS →
    if ws.any (fun w => (field (rows src h)[k.val]).overlaps w.1)
    then (field (rows src h)[k.val]).pos+(field (rows src h)[k.val]).len ≤ src.size
    else Licensed src ws [field (rows src h)[k.val]]) "original section coverage"
  let ⟨entries⟩ ← Patchelf.Research.Soname.demand (∀ i : Fin (d.size.val/16), EntryResource src ws (d.offset.val+i.val*16) force) "DYNAMIC tag or VALUE license"
  let ⟨others⟩ ← Patchelf.Research.Soname.demand (∀ k : Fin (rows src h).size, k.val ≠ di → k.val ≠ pi →
    Licensed src ws [field (rows src h)[k.val]]) "unrelated original section changed"
  let ⟨geometry⟩ ← Patchelf.Research.Soname.demand (lo+width ≤ area.len ∧ area.pos+area.len ≤ src.size ∧ n < width) "original slice geometry"
  let ⟨headKeep⟩ ← Patchelf.Research.Soname.demand (Licensed src ws [⟨area.pos,lo⟩]) "pool prefix changed"
  let ⟨postKeep⟩ ← Patchelf.Research.Soname.demand (Licensed src ws [⟨area.pos+lo+width,area.len-(lo+width)⟩]) "pool suffix changed"
  let ⟨tailWrite⟩ ← Patchelf.Research.Soname.demand ((Span.mk (area.pos+lo) width,
    rewritePathRange ((Span.mk (area.pos+lo) width).bytes src) 0 n text) ∈ ws) "missing source slice assignment"
  have res : Resource src ws h := by
    intro sh mem
    obtain ⟨k,hk,eq⟩ := Array.getElem_of_mem mem
    exact eq ▸ coverage ⟨k,hk⟩
  have pool := slice_splice valid area lo width n text geometry.1 geometry.2.1 geometry.2.2 headKeep postKeep tailWrite
  return ⟨db,pb,dk,pk,canonical valid res di pi db pb distinct dk pk
    (fun i hi => entries ⟨i,hi⟩) (fun k hk a b => others ⟨k,hk⟩ a b) pool⟩
private theorem matching (x : Except String α) (f : α → Except String β) (g : α → Except String γ) (observe : γ → β)
    (each : ∀ a, f a = (g a).map observe) : (x >>= f) = (x >>= g).map observe := by
  cases x <;> simp [bind,Except.bind,Except.map,each]

theorem qualify_exact (src : ByteArray) (ws : Words) (h : ElfHeader) (di pi lo width n : Nat)
    (text : ByteArray) (force : Bool) :
    qualifyBefore src ws h di pi lo width n text force =
    qualifyCanonical src ws h di pi lo width n text force := by
  unfold qualifyBefore qualifyCanonical canonicalResources
  iterate 13 (apply matching; rintro ⟨_⟩)
  rfl

def before (src : ByteArray) (ws : Words) (h : ElfHeader)
    (lic : Licensed src ws []) (head : Parse.parseHeader src = .ok h)
    (old : StringSection) (pi lo hi width : Nat) (text : ByteArray) (force : Bool) :
    Except String (Checked src ws h) := do
  let e := original src h
  let facts ← ModeValidity.originalFacts e pi old text lo hi
  match idx : e.dynamicIdx with
  | none => throw "original DYNAMIC section is absent"
  | some di =>
    let ⟨bridge⟩ ← qualifyBefore src ws h di pi lo width (hi-lo) text force
    let d := (rows src h)[di]'bridge.dynBound
    let dyn := Decode.decodeDynamic src d.offset.val (d.size.val/16)
    let ⟨inside⟩ ← ModeValidity.demand (di < e.sections.size) "original DYNAMIC section is out of bounds"
    let ⟨dynSource⟩ ← ModeValidity.demand (e.dynamic = some dyn) "original dynamic decoders disagree"
    let ⟨poolSource⟩ ← ModeValidity.demand ((field ((rows src h)[pi]'bridge.poolBound)).bytes src = old.bytes)
      "original pool decoders disagree"
    let ⟨geom⟩ ← ModeValidity.demand (Licensed src ws [⟨0,64⟩] ∧
      (∀ k : Fin h.phnum.toNat, Licensed src ws [pcell h k]) ∧
      (∀ k : Fin h.shnum.toNat, Licensed src ws [scell h k])) "original declaration frame conflicts"
    let ⟨cover⟩ ← ModeValidity.demand (∀ k : Fin (rows src h).size, (rows src h)[k].type ≠ Layout.ShType.SHT_NOBITS →
      if ws.any (fun w => (field (rows src h)[k]).overlaps w.1)
      then (field (rows src h)[k]).pos+(field (rows src h)[k]).len ≤ src.size
      else Licensed src ws [field (rows src h)[k]]) "original section frame conflicts"
    have complete : Resource src ws h := by
      intro sh mem
      obtain ⟨k,hk,eq⟩ := Array.getElem_of_mem mem
      exact eq ▸ cover ⟨k,hk⟩
    have canonicalEq : model src ws h =
        (e.updateSectionContent pi (.strtab ⟨rewritePathRange old.bytes lo hi text⟩)).updateSectionContent di
          (.dynamic (dyn.map (ModeValidity.retag force))) := by
      simpa only [poolSource,Nat.add_sub_of_le facts.ordered] using bridge.equality
    have good := facts.valid dyn dynSource idx inside force
    have valid : (model src ws h).IsValid := by rw [canonicalEq]; exact good.1
    have checked : validateElfFile (model src ws h) = Except.ok () := by rw [canonicalEq]; exact good.2
    return fromDerived src ws h lic head ⟨geom.1,geom.2.1,geom.2.2⟩ complete valid checked

theorem demand_covered (b : Resource src ws h) :
    ∃ checked, ModeValidity.demand (∀ k : Fin (rows src h).size, (rows src h)[k].type ≠ Layout.ShType.SHT_NOBITS →
      if ws.any (fun w => (field (rows src h)[k]).overlaps w.1)
      then (field (rows src h)[k]).pos+(field (rows src h)[k]).len ≤ src.size
      else Licensed src ws [field (rows src h)[k]]) "original section frame conflicts" = .ok checked := by
  have yes := fun (k : Fin (rows src h).size) => b _ (Array.getElem_mem k.isLt)
  exact ⟨⟨yes⟩,by unfold ModeValidity.demand; split <;> first | rfl | contradiction⟩

private theorem bindK (x : Except String α) (f g : α → Except String β) (eq : ∀ a, f a = g a) :
    (x >>= f) = (x >>= g) := congrArg (fun k => x >>= k) (funext eq)

private theorem mapBindK (x : Except String α) (f : α → β) (g : β → Except String γ) (k : α → Except String γ)
    (each : ∀ a, g (f a) = k a) : ((x.map f) >>= g) = (x >>= k) := by
  cases x <;> simp [bind,Except.bind,Except.map,each]

theorem shared_exact (src : ByteArray) (ws : Words) (h : ElfHeader)
    (lic : Licensed src ws []) (head : Parse.parseHeader src = .ok h)
    (old : StringSection) (pi lo hi width : Nat) (text : ByteArray) (force : Bool) :
    before src ws h lic head old pi lo hi width text force =
    validateOriginal src ws h lic head old pi lo hi width text force := by
  unfold before validateOriginal
  apply bindK
  intro facts
  split <;> split
  · rfl
  · rename_i h1 _ h2; have hn := h1.symm.trans h2; contradiction
  · rename_i _ h1 h2; have hn := h1.symm.trans h2; contradiction
  rename_i di hi1 dj hi2
  obtain rfl := Option.some.inj (hi1.symm.trans hi2)
  rw [qualify_exact]
  unfold qualifyCanonical
  apply mapBindK
  rintro ⟨⟨res,bridge⟩⟩
  obtain ⟨w,eq⟩ := demand_covered res
  repeat first | apply bindK; rintro ⟨_⟩
  rw [eq]
  rfl
end OriginalComparison.ModeImage
#print axioms OriginalComparison.ModeImage.shared_exact
