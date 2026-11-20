import TypedRows
open Patchelf.Elf Patchelf.Elf.Adapter
namespace Patchelf.Research.FittingSlot
deriving instance DecidableEq for StringTable

def fact (p : Prop) [Decidable p] : Option (PLift p) := if h : p then some ⟨h⟩ else none

abbrev pick (o : Option α) : Option { a // o = some a } := o.attach

structure PoolOwner (e : ElfFile) (i : Nat) : Prop where
  typed : ∀ h : i < e.sections.size, (e.sections[i]'h).type = Layout.ShType.SHT_STRTAB
  idx : e.dynstrIdx = some i
  header : i ≠ e.header.shstrndx.toNat
  interp : ∀ j, e.interpIdx = some j → j ≠ i
abbrev putPool (e : ElfFile) (i : Nat) (p : StringTable) := e.updateSectionContent i (.strtab p)
theorem PoolOwner.types (q : PoolOwner e i) (p : StringTable) (ty : Layout.ShType) :
    (putPool e i p).findUniqueTypeIdx ty = e.findUniqueTypeIdx ty :=
  e.updateSectionContent_findUniqueTypeIdx _ _ _ (fun h => (q.typed h).symm)
theorem PoolOwner.away (q : PoolOwner e i) (ty : Layout.ShType) (diff : ty ≠ Layout.ShType.SHT_STRTAB)
    (hj : e.findUniqueTypeIdx ty = some j) : j ≠ i := by
  intro eq; subst eq
  obtain ⟨h,got⟩ := ElfFile.findUniqueTypeIdx_section_type e ty _ hj
  exact diff (got.symm.trans (q.typed h))
theorem keepOpt {α : Type} (p : StringTable) (idx : Option Nat) (vals : Option α)
    (f : α → SectionContent) (diff : ∀ j, idx = some j → j ≠ i) :
    applyOpt (putPool e i p) idx vals f = putPool (applyOpt e idx vals f) i p := by
  cases eq : idx with
  | none => rfl
  | some n =>
    cases vals with
    | none => rfl
    | some x => exact ElfFile.updateSectionContent_comm e i n _ _ (Ne.symm (diff _ eq))
theorem PoolOwner.typeOpt (q : PoolOwner e i) {α : Type} (p : StringTable) (ty : Layout.ShType)
    (diff : ty ≠ Layout.ShType.SHT_STRTAB) (vals : Option α) (f : α → SectionContent) :
    applyOpt (putPool e i p) ((putPool e i p).findUniqueTypeIdx ty) vals f =
      putPool (applyOpt e (e.findUniqueTypeIdx ty) vals f) i p := by
  rw [q.types]
  apply keepOpt _ _ _ _
  intro j hj
  exact q.away ty diff hj

theorem PoolOwner.content (q : PoolOwner e i) (p : StringTable) (ty : Layout.ShType)
    (diff : ty ≠ Layout.ShType.SHT_STRTAB) :
    (putPool e i p).contentAt ((putPool e i p).findUniqueTypeIdx ty) = e.contentAt (e.findUniqueTypeIdx ty) := by
  rw [q.types]
  cases eq : e.findUniqueTypeIdx ty with
  | none => rfl
  | some j => exact ElfFile.updateSectionContent_contentAt_some_ne _ _ _ _ (q.away ty diff eq)

structure NoopFields (e : ElfFile) (v : ValidElfFile) : Prop where
  header : v.header = e.header
  programs : v.phdrs = e.phdrs
  symbols : applyDynsym e v.dynsym = e
  dyn : applyDynamic e v.dynamic = e
  vs : applyVersym e v.versym = e
  sysv : applySysvHash e v.sysvHash = e
  gnu : applyGnuHash e v.gnuHash = e
  need : applyVerneed e v.verneed = e
  interp : applyInterp e v.interp = e

theorem PoolOwner.symbols (q : PoolOwner e i) (s : Option (SymbolSection ds)) (p : StringSection)
    (h : ds.SizeLE p) :
    applyDynsym (putPool e i p.toTable) (s.map (·.rebase h)) = putPool (applyDynsym e s) i p.toTable := by
  cases s with
  | none =>
    unfold applyDynsym ElfFile.dynsymIdx
    rw [q.types]
    cases e.findUniqueTypeIdx Layout.ShType.SHT_DYNSYM <;> rfl
  | some sym =>
    unfold applyDynsym ElfFile.dynsymIdx
    simp only [Option.map_some]
    rw [q.types]
    cases hi : e.findUniqueTypeIdx Layout.ShType.SHT_DYNSYM with
    | none => rfl
    | some j =>
      simp only [applyOpt,symbols_rebase]
      exact ElfFile.updateSectionContent_comm e i j _ _ (Ne.symm (q.away _ (by decide) hi))


theorem PoolOwner.dynamic (q : PoolOwner e i) (p : StringSection) (d : DynamicSection ds)
    (h : ds.SizeLE p) (raw : Array DynEntry) (selected : e.dynamic = some raw)
    (idx : e.dynamicIdx = some k) :
    applyDynamic (putPool e i p.toTable) (some (d.rebase h)) =
      putPool (applyDynamic e (some d)) i p.toTable := by
  have lookup : (putPool e i p.toTable).dynamic = e.dynamic := by
    unfold ElfFile.dynamic ElfFile.dynamicIdx
    rw [q.content _ _ (by decide)]
  unfold applyDynamic
  rw [show (putPool e i p.toTable).dynamicIdx = e.dynamicIdx from q.types _ _,idx,lookup,selected]
  dsimp only
  rw [rows_rebase]
  exact ElfFile.updateSectionContent_comm e i k _ _ (Ne.symm (q.away Layout.ShType.SHT_DYNAMIC (by decide) idx))

theorem PoolOwner.versionNeed (q : PoolOwner e i) (p : StringTable) (vn : Option VerneedSection) :
    applyVerneed (putPool e i p) vn = putPool (applyVerneed e vn) i p := by
  have raw : (putPool e i p).verneedRaw = e.verneedRaw := by
    unfold ElfFile.verneedRaw ElfFile.verneedIdx
    rw [q.content _ _ (by decide)]
  unfold applyVerneed ElfFile.verneedIdx
  rw [raw]
  exact q.typeOpt _ Layout.ShType.SHT_GNU_VERNEED (by decide) _ _

theorem PoolOwner.interpreter (q : PoolOwner e i) (p : StringTable) (v : Option InterpSection) :
    applyInterp (putPool e i p) v = putPool (applyInterp e v) i p := by
  unfold applyInterp ElfFile.interpIdx
  rw [ElfFile.updateSectionContent_findIdxByName _ _ _ _ q.header]
  exact keepOpt _ _ _ _ q.interp

theorem sameMode (d : DynamicSection ds) (p : StringSection) (h : ds.SizeLE p) (o : Fin p.size)
    (old : Fin ds.size) (atOld : o.val = old.val) (mode : Bool)
    (same : d.setRpathTag mode old = d) :
    (d.rebase h).setRpathTag mode o = d.rebase h := by
  have off : o = old.castLE h := Fin.ext atOld
  rw [off]
  rw [← same]
  cases mode <;> rfl


theorem PoolOwner.adapter (q : PoolOwner e i) (v : ValidElfFile) (base : NoopFields e v)
    (p : StringSection) (grow : v.dynstr.SizeLE p) (off : Fin p.size)
    (old : Fin v.dynstr.size) (coord : off.val = old.val) (mode : Bool)
    (d : DynamicSection v.dynstr) (has : v.dynamic = some d) (same : d.setRpathTag mode old = d)
    (idx : e.dynamicIdx = some k) (raw : e.dynamic = some rows) :
    toElfFile e (setPathInPool v mode p grow off) = putPool e i p.toTable := by
  have sym := q.symbols v.dynsym p grow
  rw [base.symbols] at sym
  have dyn := q.dynamic p d grow rows raw idx
  rw [← has,base.dyn] at dyn
  have vs := q.typeOpt p.toTable Layout.ShType.SHT_GNU_VERSYM (by decide) v.versym SectionContent.versym
  change applyVersym _ _ = putPool (applyVersym e v.versym) i _ at vs
  rw [base.vs] at vs
  have sysv : applySysvHash (putPool e i p.toTable) v.sysvHash = putPool e i p.toTable := by
    calc
      _ = putPool (applySysvHash e v.sysvHash) i p.toTable := q.typeOpt _ Layout.ShType.SHT_HASH (by decide) _ _
      _ = _ := by rw [base.sysv]
  have gnu : applyGnuHash (putPool e i p.toTable) v.gnuHash = putPool e i p.toTable := by
    calc
      _ = putPool (applyGnuHash e v.gnuHash) i p.toTable := q.typeOpt _ Layout.ShType.SHT_GNU_HASH (by decide) _ _
      _ = _ := by rw [base.gnu]
  have vn := q.versionNeed p.toTable v.verneed
  rw [base.need] at vn
  have ip := q.interpreter p.toTable v.interp
  rw [base.interp] at ip
  unfold toElfFile setPathInPool
  dsimp only
  simp only [applyDynstr,q.idx]
  rw [show e.updateSectionContent i (.strtab ⟨p.bytes⟩) = putPool e i p.toTable from rfl,sym,has]
  simp only [Option.map_some,sameMode d p grow off old coord mode same,dyn,vs,sysv,gnu,vn,ip,base.header,base.programs]
  rw [← ElfFile.updateSectionContent_header e i (.strtab p.toTable),← ElfFile.updateSectionContent_phdrs e i (.strtab p.toTable)]

end Patchelf.Research.FittingSlot
