import NamedRows
open Patchelf Elf CLI EarlierRoot
namespace PrefixAdd
/-- Only the DYNAMIC and symbol string offsets may depend on a larger capacity.
    In this source family the remaining section roles, names and payload wellformedness are retained. -/
def TypedShape (a b : ElfFile) : Prop :=
  a.header.phnum=b.header.phnum ∧ a.header.shnum=b.header.shnum ∧ a.header.phentsize=b.header.phentsize ∧
  a.header.shentsize=b.header.shentsize ∧ a.header.shstrndx=b.header.shstrndx ∧
  a.phdrs.size=b.phdrs.size ∧ a.sections.size=b.sections.size ∧
  (∀ i : Fin b.sections.size, ∃ j : Fin a.sections.size, i.val=j.val ∧
    b.sections[i].name=a.sections[j].name ∧ b.sections[i].type=a.sections[j].type ∧
    (ElfFile.Section.strtabWellFormedB b.sections[i])=(ElfFile.Section.strtabWellFormedB a.sections[j]) ∧ (ElfFile.Section.contentWellFormedB b.sections[i])=(ElfFile.Section.contentWellFormedB a.sections[j])) ∧
  (b.shstrtab.map (·.bytes))=(a.shstrtab.map (·.bytes))
instance (a b : ElfFile) : Decidable (TypedShape a b) := by unfold TypedShape; infer_instance
private theorem shaped (v : a.IsValid) (h : TypedShape a b) :
    b.headerCountsConsistent ∧ b.sectionsWellFormed ∧ b.strtabsWellFormed ∧ b.sectionsContentWellFormed ∧
      b.sectionsAtDistinctTypes ∧ b.namedSectionsUnique := by
  obtain ⟨ph,sh,pe,se,si,pn,sn,keys,names⟩ := h
  have old (i) (h : i<b.sections.size) : i<a.sections.size := sn ▸ h
  have r (i) (h : i<b.sections.size) :
      b.sections[i].name=(a.sections[i]'(old i h)).name ∧ b.sections[i].type=(a.sections[i]'(old i h)).type ∧
      (ElfFile.Section.strtabWellFormedB b.sections[i])=(ElfFile.Section.strtabWellFormedB (a.sections[i]'(old i h))) ∧
      (ElfFile.Section.contentWellFormedB b.sections[i])=(ElfFile.Section.contentWellFormedB (a.sections[i]'(old i h))) := by
    obtain ⟨⟨j,hj⟩,eq,k⟩ := keys ⟨i,h⟩; dsimp at eq; subst j; exact k
  have transfer (f : Elf.Section → Bool) (cell : ∀ i (h : i<b.sections.size), f b.sections[i]=f (a.sections[i]'(old i h))) :
      a.sections.all f=true → b.sections.all f=true := by
    simp only [Array.all_eq_true]
    intro ha i hi; rw [cell i hi]; exact ha i (old i hi)
  have typ (t) (u : a.typeUniqueAt t) : b.typeUniqueAt t := by
    intro i hi j hj ai aj
    exact u i (old i hi) j (old j hj) ((r i hi).2.1 ▸ ai) ((r j hj).2.1 ▸ aj)
  have nam (st) (n) (u : a.nameUniqueAt st n) : b.nameUniqueAt st n := by
    intro i hi j hj ai aj
    exact u i (old i hi) j (old j hj) ((r i hi).1 ▸ ai) ((r j hj).1 ▸ aj)
  refine ⟨?_,?_,transfer _ (fun i h => (r i h).2.2.1) v.strtabs_wf,
    transfer _ (fun i h => (r i h).2.2.2) v.content_wf,?_,?_⟩
  · simpa only [ElfFile.headerCountsConsistent,←ph,←sh,←pe,←se,←si,←pn,←sn] using v.header_counts
  · intro pos
    rw [(r 0 pos).2.1]; exact v.sections_wf (old 0 pos)
  · obtain ⟨d,s,h,g,n,y⟩ := v.types_distinct
    exact ⟨typ _ d,typ _ s,typ _ h,typ _ g,typ _ n,typ _ y⟩
  · have un := v.names_unique
    unfold ElfFile.namedSectionsUnique at un ⊢
    cases x : a.shstrtab with
    | none => cases y : b.shstrtab <;> simp_all
    | some st =>
      cases y : b.shstrtab with
      | none => trivial
      | some ns =>
        simp only [x,y,Option.map_some,Option.some.injEq] at names
        cases st; cases ns; cases names; rw [x] at un
        exact ⟨nam _ _ un.1,nam _ _ un.2⟩

def valid (o : Original src arg dest path) (m : Model o.q) : Except String (PLift m.elf.IsValid) := do
  let a := o.parsed.elf
  let b := m.elf
  let some ⟨ds,oldPool⟩ := a.dynstr.attach | throw "original named pool absent"
  let some ⟨ns,newPool⟩ := b.dynstr.attach | throw "assigned named pool absent"
  let some ⟨rs,oldRows⟩ := a.dynamic.attach | throw "original named DYNAMIC absent"
  let some ⟨ts,newRows⟩ := b.dynamic.attach | throw "assigned named DYNAMIC absent"
  let some ⟨sy,oldSyms⟩ := a.dynsym.attach | throw "original DYNSYM absent"
  let some ⟨ny,newSyms⟩ := b.dynsym.attach | throw "assigned DYNSYM absent"
  let ⟨sk⟩ ← needProof (TypedShape a b) "retained typed section or header role differs"
  let ⟨grow,ne,same⟩ ← needProof (ds.bytes.size<ns.bytes.size ∧ 0<ts.size ∧ sy.size=ny.size) "string capacity or record count"
  let ⟨keys⟩ ← needProof (∀ i : Fin ny.size, ny[i].st_name=(sy[i.val]'(by rw [same]; exact i.isLt)).st_name) "symbol name ordinal changed"
  let ⟨stop,uses⟩ ← needProof ((∀ i : Fin ts.size, ts[i].tag=DynTag.null ↔ i.val+1=ts.size) ∧
    ∀ i : Fin ts.size, ts[i].isStringRef=true → ts[i].value.toNat=ds.bytes.size ∨
      ∃ j : Fin rs.size, rs[j].isStringRef=true ∧ rs[j].value=ts[i].value) "typed first stop or string operand lacks original support"
  return ⟨by
    obtain ⟨cnt,sec,st,content,types,nsu⟩ := shaped o.parsed.isValid sk
    refine ⟨cnt,sec,st,⟨?_,?_⟩,?_,content,types,nsu⟩
    · intro rows hx; cases Option.some.inj (hx.symm.trans newRows)
      refine ⟨ne,(stop ⟨ts.size-1,by omega⟩).2 (by dsimp;omega),?_⟩
      intro i hi hi';have := (stop ⟨i,hi⟩).1 hi'; dsimp at this;omega
    · intro es dt hx hs i hi live
      cases Option.some.inj (hx.symm.trans newRows);cases Option.some.inj (hs.symm.trans newPool)
      rcases uses ⟨i,hi⟩ live with h|⟨j,liveOld,eq⟩
      · change ts[i].value.toNat=ds.bytes.size at h; exact h ▸ grow
      · have bound := o.parsed.isValid.dynamic_wf.2 rs ds oldRows oldPool j j.isLt liveOld
        exact eq ▸ Nat.lt_trans bound grow
    · intro syms st hx hs i hi
      cases Option.some.inj (hx.symm.trans newSyms);cases Option.some.inj (hs.symm.trans newPool)
      have hkey : ny[i].st_name = (sy[i]'(by omega)).st_name := keys ⟨i,hi⟩
      rw [hkey]
      exact (o.parsed.isValid.dynsym_wf sy ds oldSyms oldPool i (by omega)).imp_right (Nat.lt_trans · grow)⟩

theorem parsed {src text : ByteArray} {q : Offer src text} (m : Model q) (v : m.elf.IsValid) :
    parse (StoredNeeded.emit src q.ws)=.ok (⟨m.elf,v⟩ : ParsedElf) := by
  have img : parseImage (StoredNeeded.emit src q.ws)=.ok m.elf := m.image
  simp only [parse,img,bind,Except.bind,v,dif_pos,pure,Except.pure]
end PrefixAdd
