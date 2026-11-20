import SonameProjection
import Patchelf.Elf.VersionDefinitions

namespace Patchelf.Research.SonameVerdef.Runtime
open Elf ClassView StoredNeeded

abbrev coord := "runtime string-table coordinate"
abbrev missing := "missing tag"
abbrev origin := "DYNAMIC runtime mapping differs from its file origin"

/-- On the direct runtime profile, DT_VERDEF, DT_VERDEFNUM and DT_STRTAB/STRSZ independently
    elect their own owners. The caller supplies a bounded definition storage extent in bytes. -/
def observe (extent : Nat) (bs : ByteArray) : Except String (ByteArray × Array (Nat × ByteArray)) := do
  let v ← view bs
  need (v.i386Pages bs).isNone "expected direct runtime"
  let r ← v.directStringRole bs origin coord missing
  let va ← versionDefinitionTagValue r.rows 0x6ffffffc
  let count ← versionDefinitionTagValue r.rows 0x6ffffffd
  let tab ← v.backing bs va extent
  let rows := tab.bytes bs
  return (rows, ← definitionNames v.format rows count ⟨r.pool.bytes bs⟩)

structure Result (extent : Nat) (src : ByteArray) (ws : Words) where
  seen : ByteArray × Array (Nat × ByteArray)
  source : observe extent src = .ok seen
  target : observe extent (emit src ws) = .ok seen

def qualify (extent : Nat) (src : ByteArray) (v : View) (ws : Words) (vr : view src = .ok v) :
    Except String (Result extent src ws) := do
  let ⟨f,hf⟩ ← marked (identify src)
  let ⟨fmt⟩ ← Soname.demand (f.wide = v.format.wide ∧ f.msb = v.format.msb) "inconsistent format"
  have eq : f = v.format := by cases f; cases h : v.format; simp_all
  let ⟨frame⟩ ← Soname.demand (Licensed src ws (MappedElection.support src v)) "changed runtime selector"
  let geom := MappedElection.selectors _ _ _ (eq ▸ hf) vr frame
  let ⟨direct⟩ ← Soname.demand ((v.i386Pages src).isNone = true) "expected direct runtime"
  let ⟨i,hi⟩ ← marked (uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC")
  let ⟨ix⟩ ← Soname.demand (i < v.segments.size) "invalid program index"
  let p := v.format.field src v.format.program (v.phBase i)
  let ⟨dyn,hd⟩ ← marked (v.backing src (p .address) (p .fileSize))
  let ⟨pos⟩ ← Soname.demand (dyn.pos = p .offset) "inconsistent runtime DYNAMIC"
  let ⟨active,ha⟩ ← marked (v.format.rows src dyn)
  let ⟨rows,hr⟩ ← Soname.qualifyRows v.format src ws dyn active.size
  let ⟨poolVA,hp⟩ ← marked (dynamicValue active 5 coord missing)
  let ⟨poolLen,hl⟩ ← marked (dynamicValue active 10 coord missing)
  let ⟨defVA,hv⟩ ← marked (versionDefinitionTagValue active 0x6ffffffc)
  let ⟨count,hc⟩ ← marked (versionDefinitionTagValue active 0x6ffffffd)
  let ⟨pv,ep⟩ ← marked (dynamicValue rows 5 coord missing)
  let ⟨pl,el⟩ ← marked (dynamicValue rows 10 coord missing)
  let ⟨dv,ev⟩ ← marked (versionDefinitionTagValue rows 0x6ffffffc)
  let ⟨num,ec⟩ ← marked (versionDefinitionTagValue rows 0x6ffffffd)
  let ⟨same⟩ ← Soname.demand (pv = poolVA ∧ pl = poolLen ∧ dv = defVA ∧ num = count)
    "changed selected runtime version coordinates"
  let ⟨pool,ps⟩ ← marked (v.backing src poolVA poolLen)
  let ⟨tab,ts⟩ ← marked (v.backing src defVA extent)
  let ⟨lic⟩ ← Soname.demand (Licensed src ws [pool,tab]) "changed runtime version-definition bytes"
  let ⟨names,hn⟩ ← marked (definitionNames v.format (tab.bytes src) count ⟨pool.bytes src⟩)
  have he := Soname.program_field v src ws frame i ix
  have dynread : v.backing src (v.format.field src v.format.program (v.phBase i) .address)
      (v.format.field src v.format.program (v.phBase i) .fileSize) = .ok dyn := hd
  have hpos : dyn.pos = v.format.field src v.format.program (v.phBase i) .offset := pos
  have source : observe extent src = .ok (tab.bytes src,names) := by
    simp only [observe,vr,direct,View.directStringRole,hi,dynread,hpos,ha,hp,hl,ps,hv,hc,ts,hn,need,
      beq_self_eq_true,if_true,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have target : observe extent (emit src ws) = .ok (tab.bytes src,names) := by
    simp only [observe,geom.1,geom.2.1,direct,View.directStringRole,hi,he,Soname.backing v src ws frame,
      dynread,hpos,hr,ep,el,ev,ec,same.1,same.2.1,same.2.2.1,same.2.2.2,ps,ts,
      emit_read lic (show pool ∈ [pool,tab] by simp),emit_read lic (show tab ∈ [pool,tab] by simp),hn,need,
      beq_self_eq_true,if_true,Bind.bind,Except.bind,Pure.pure,Except.pure]
  return ⟨_,source,target⟩

#print axioms qualify
end Patchelf.Research.SonameVerdef.Runtime
