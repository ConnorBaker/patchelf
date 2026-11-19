import EmittedProtection
import PresealOwner

namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec NameOnly.RuntimeCore GapLoadDesired PageRehome

/-- The projection of InsertionContext.observe onto its DYNAMIC/LOAD/RELRO
obligations. The two program selectors use this file's actual decoded PHT. -/
def protectionReadback (programs : List Program) (oldRelro : Program) : Prop :=
  ∃ d r, programs.filter (fun p => p.kind.val == 2) = [d] ∧
    programs.filter (fun p => p.kind.val == 0x6474e552) = [r] ∧
    0 < d.memorySize.val ∧ d.fileSize = d.memorySize ∧ d.flags.val.testBit 1 = true ∧
    PresealWritableOwner programs d.address.val d.memorySize.val d.offset.val ∧
    (r.address.val ≤ d.address.val ∧ d.address.val+d.memorySize.val ≤ r.address.val+r.memorySize.val) ∧
    ∀ p ∈ [4096,16384,65536], RoundedCoverage.covered p r.address.val
      (r.address.val+r.memorySize.val) d.address.val d.memorySize.val ∧
      (GlibcPHTObserver.down p r.address.val,GlibcPHTObserver.down p (r.address.val+r.memorySize.val)) =
      (GlibcPHTObserver.down p oldRelro.address.val,GlibcPHTObserver.down p (oldRelro.address.val+oldRelro.memorySize.val))

theorem construct_protection_readback
    (c : PlacementConditions true source doc mode path rx rw relro dyn ri wi li di sym got ss ps)
    (old : InsertionContext.observe source doc watch = .ok observation) :
    let fields := sourceFields true source doc mode path rx rw relro ri wi li di sym got ss ps
    let e := sourceBacking true source doc mode path rw relro wi li
    let width := requestedDynamicSize doc mode path
    let atRow := fun i => doc.image.header.phoff.val+i*56
    let agrees := fun i => ProgramColumnsCompatible source doc.image.order (atRow i) fields
    let desired := dynamicDesired dyn rw e width
    let wanted := {relro with
      address := GapExpectedPrograms.word (relro.address.val-e)
      memorySize := GapExpectedPrograms.word (relro.memorySize.val+e)}
    keepsBytes source doc.image.order fields 0 64 = true →
    (∀ item ∈ doc.image.programs.zipIdx, agrees item.2 (loadColumns true (item.1.kind.val == 1))
      (loadDesired rw rx wi ri e (requestedPoolSize doc mode path) item)) →
    agrees di (loadColumns true true) desired →
    agrees wi (fun col => col != 1) rw → agrees di (fun col => col != 1) dyn →
    agrees li (fun col => !(col == 3 || col == 6)) wanted → e ≤ rw.address.val % 4096 →
    ∃ target programs, constructWithReuse true source doc mode path = .ok target ∧
      runtimeHeader target = .ok (doc.image.order,doc.image.header) ∧
      readPrograms target doc.image.order doc.image.header = .ok programs ∧ protectionReadback programs relro := by
  intro fields e width atRow agrees desired wanted kept loads dynCols rwFlags dynFlags relroCols budget
  have kindRel := (scalar_programs_load_fields doc fields
    (loadDesired rw rx wi ri e (requestedPoolSize doc mode path)) true (fun _ _ => loadDesired_kind) loads).imp
    (fun _ _ rel => rel.1)
  obtain ⟨target,r,built,header,readRows,relroOnly,nominal,rounded,keeps⟩ :=
    emitted_protection c old kept kindRel relroCols
  obtain ⟨d,one,offset,address,file,mem⟩ :=
    scalar_dynamic_selected doc fields dyn desired di c.dynamicSelected kindRel dynCols
  obtain ⟨d',one',writeBit⟩ := scalar_dynamic_writable doc fields dyn desired di c.dynamicSelected
    kindRel dynCols dynFlags (source_selected_dynamic_writable c.dynamicSelected old)
  have eq := (List.cons.inj (one'.symm.trans one)).1
  subst d'
  have fits : width < 256^8 := (c.scalarResources (doc.image.header.phoff.val+56*di+40,width)
    (by simp [patchesWithBacking,width])).1
  have oa : rw.offset.val-e < 256^8 := lt_of_le_of_lt (Nat.sub_le ..) rw.offset.isLt
  have va : rw.address.val-e < 256^8 := lt_of_le_of_lt (Nat.sub_le ..) rw.address.isLt
  have off : d.offset.val = rw.offset.val-e := (congrArg Fin.val offset).trans (Nat.mod_eq_of_lt oa)
  have addr : d.address.val = rw.address.val-e := (congrArg Fin.val address).trans (Nat.mod_eq_of_lt va)
  have size : d.memorySize.val = width := (congrArg Fin.val mem).trans (Nat.mod_eq_of_lt fits)
  refine ⟨target,_,built,header,readRows,d,r,one,relroOnly,?_,file.trans mem.symm,writeBit,?_⟩
  · rw [size]; exact GapSourceGeometry.dynamicPositive
  · rw [addr,size,off]
    exact ⟨scalar_preseal_owner c loads rwFlags,nominal,fun p hp => ⟨rounded p hp,keeps.mpr budget p hp⟩⟩
end ElfDenotation.GapInsertion
