import Patchelf.Elf.ClassSoname

namespace Patchelf.Research.FreshSoname
open Elf ClassView StoredNeeded

deriving instance DecidableEq for Span

abbrev origin := "DYNAMIC runtime mapping differs from its file origin"
abbrev coord := "runtime string-table coordinate"

def requireFact (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then pure ⟨h⟩ else throw why

structure DualPlan (src : ByteArray) (w : View) (prog : Nat → Slot → Nat)
    (tab names : Span) (rows : Array (Nat × Nat)) where
  ns : ClassView.Section
  di : Nat
  header : w.sections[w.names]? = some ns
  index : uniqueIndex w.segments (·.kind == 2) "runtime DYNAMIC" = .ok di
  valid : di < w.segments.size
  dyn : ClassView.Section
  pool : ClassView.Section
  named : w.section src ".dynamic" = .ok dyn
  str : w.section src ".dynstr" = .ok pool
  backed : dyn.kind ≠ 8
  link : (dyn.kind == 6 && pool.kind == 3 && w.sections[dyn.link]? == some pool) = true
  table : dyn.file = tab
  strings : pool.file = names
  runtimeTable : w.backingWith src.size prog (prog di .address) (prog di .fileSize) = .ok tab
  actualPos : tab.pos = prog di .offset
  va : Nat
  len : Nat
  selectedVA : dynamicValue rows 5 coord "missing tag" = .ok va
  selectedSize : dynamicValue rows 10 coord "missing tag" = .ok len
  runtimePool : w.backingWith src.size prog va len = .ok names

/-- Only the source shstrtab, planned numeric rows, and planned PHT/SHT fields are read. -/
def qualifyDual (src : ByteArray) (w : View) (prog : Nat → Slot → Nat)
    (tab names : Span) (rows : Array (Nat × Nat)) : Except String (DualPlan src w prog tab names rows) := do
  let ⟨ns,nh⟩ ← stored w.sections[w.names]?
  let ⟨di,id⟩ ← marked (uniqueIndex w.segments (·.kind == 2) "runtime DYNAMIC")
  let ⟨iv⟩ ← requireFact (di < w.segments.size) "invalid DYNAMIC ordinal"
  let ⟨dyn,hd⟩ ← marked (w.section src ".dynamic")
  let ⟨pool,hp⟩ ← marked (w.section src ".dynstr")
  let ⟨backed⟩ ← requireFact (dyn.kind ≠ 8) "required backed DYNAMIC"
  let ⟨link⟩ ← requireFact ((dyn.kind == 6 && pool.kind == 3 && w.sections[dyn.link]? == some pool) = true)
    "string section ownership"
  let ⟨dt⟩ ← requireFact (dyn.file = tab) "wrong source DYNAMIC role"
  let ⟨ps⟩ ← requireFact (pool.file = names) "wrong planned string role"
  let ⟨rt,h⟩ ← marked (w.backingWith src.size prog (prog di .address) (prog di .fileSize))
  let ⟨rtEq⟩ ← requireFact (rt = tab) "runtime DYNAMIC mapping"
  let ⟨pos⟩ ← requireFact (tab.pos = prog di .offset) "runtime DYNAMIC origin"
  let ⟨va,ha⟩ ← marked (dynamicValue rows 5 coord "missing tag")
  let ⟨len,hl⟩ ← marked (dynamicValue rows 10 coord "missing tag")
  let ⟨rp,hr⟩ ← marked (w.backingWith src.size prog va len)
  let ⟨rpEq⟩ ← requireFact (rp = names) "runtime STRTAB extent"
  return ⟨ns,di,nh,id,iv,dyn,pool,hd,hp,backed,link,dt,ps,rtEq ▸ h,pos,va,len,ha,hl,rpEq ▸ hr⟩

theorem DualPlan.direct {src dst w prog tab pool rows} (p : DualPlan src w prog tab pool rows)
    (program : w.format.field dst w.format.program (w.phBase p.di) = prog p.di)
    (mapping : ∀ va n, w.backing dst va n = w.backingWith src.size prog va n)
    (table : w.format.rows dst tab = .ok rows) :
    w.directStringRole dst origin coord "missing tag" = .ok ⟨tab,rows,pool⟩ := by
  simp [View.directStringRole,p.index,program,mapping,p.runtimeTable,p.actualPos,p.selectedVA,
    p.selectedSize,p.runtimePool,table,need,bind,Except.bind,pure,Except.pure]

theorem dual {src dst w prog tab pool rows ss refs} (p : DualPlan src w prog tab pool rows)
    (names : p.ns.file.bytes dst = p.ns.file.bytes src)
    (program : w.format.field dst w.format.program (w.phBase p.di) = prog p.di)
    (mapping : ∀ va n, w.backing dst va n = w.backingWith src.size prog va n)
    (direct : w.i386Pages dst = none)
    (table : w.format.rows dst tab = .ok rows) (strings : pool.bytes dst = ss)
    (read : refStrings ss rows = .ok refs) :
    w.dynamicStrings dst = .ok refs ∧ runtimeStrings w dst = .ok refs ∧ w.stringRoles dst = .ok [refs,refs] := by
  have selected (name : String) : w.section dst name = w.section src name := by
    simp only [View.section,p.header,names]
  have l : w.dynamicStrings dst = .ok refs := by
    simp [View.dynamicStrings,selected,p.named,p.str,p.backed,p.link,p.table,p.strings,table,strings,
      read,bind,Except.bind,pure,Except.pure]
  have d := p.direct program mapping table
  have r : runtimeStrings w dst = .ok refs := by
    simp [runtimeStrings, direct,show w.directStringRole dst _ _ _ = .ok _ from d,strings,read,bind,Except.bind,pure,Except.pure]
  exact ⟨l,r,by simp [View.stringRoles,l,direct,r,bind,Except.bind,pure,Except.pure]⟩

#print axioms dual
end Patchelf.Research.FreshSoname
