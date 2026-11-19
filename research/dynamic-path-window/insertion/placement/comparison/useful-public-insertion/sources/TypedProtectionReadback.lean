import TypedProtectionRows
import ProtectionReadback
import SourceRuntimeEntries
import NamedScheduleSuccess
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore SharedDocument GapInsertion GapLoadDesired GapLoadGeometry

theorem action_preseal
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (action : GapProgramAction.rows rx rw relro ri wi li di (requestedPoolSize before mode path)
      (requestedDynamicSize before mode path) (sourceBacking true source before mode path rw relro wi li)
      before.image.programs = .ok programs)
    (poolNoWrap : rx.address.val+rx.fileSize.val+requestedPoolSize before mode path ≤ 2^64) :
    PresealWritableOwner programs (rw.address.val-sourceBacking true source before mode path rw relro wi li)
      (requestedDynamicSize before mode path) (rw.offset.val-sourceBacking true source before mode path rw relro wi li) := by
  let backing := sourceBacking true source before mode path rw relro wi li
  let width := requestedDynamicSize before mode path
  obtain ⟨shape,valid,_⟩ := GapProgramAction.action_geometry c action poolNoWrap
  have selected := GapSourceGeometry.selected_mem (test := fun p => p.kind.val == 1 && p.flags.val == 6) c.rwSelected
  have sourceAt := List.mk_mem_zipIdx_iff_getElem?.mp selected.1
  obtain ⟨bound,equation⟩ := List.getElem?_eq_some_iff.mp sourceAt
  have related := List.mapM_eq_ok_iff_forall₂.mp action
  have count : before.image.programs.length = programs.length := by simpa using related.length_eq
  have outputBound : wi < programs.length := by omega
  let owner := programs[wi]
  have computed := related.get (by simpa using bound) outputBound
  have cols := shape.get (by simpa using bound) outputBound
  simp only [List.get_eq_getElem,List.getElem_zipIdx,Nat.zero_add,equation] at computed cols
  have kinds : rw.kind.val = 1 ∧ rw.flags.val = 6 := by simpa using selected.2
  obtain ⟨addr,off,file⟩ := cols.2 kinds.1
  have oa : owner.address.val = rw.address.val-backing := by simpa only [owner,backing,Prod.snd,↓reduceIte] using addr
  have oo : owner.offset.val = rw.offset.val-backing := by simpa only [owner,backing,Prod.snd,↓reduceIte] using off
  have ofile : owner.fileSize.val = rw.fileSize.val+backing := by simpa only [owner,backing,Prod.snd,↓reduceIte] using file
  have flags : owner.flags = rw.flags := (GapProgramAction.row_permissions computed).2
  have covered := GapPlacementGeometry.covered (source := source) (before := before) (mode := mode) (path := path)
    (rw := rw) (relro := relro) (wi := wi) (li := li)
  change width ≤ rw.fileSize.val+backing at covered
  have okind : owner.kind.val = 1 := by
    change (programs[wi]).kind.val = 1
    rw [cols.1]; exact kinds.1
  have hit : SharedLoadGeometry.candidate (rw.address.val-backing) width owner = true := by
    simp only [SharedLoadGeometry.candidate,okind,beq_self_eq_true,Bool.true_and,oa,ofile]
    simp only [decide_eq_true_eq,Bool.and_eq_true]
    exact ⟨Nat.le_refl _,Nat.add_le_add_left covered _⟩
  have mapping := GapPlacementGeometry.mapping c programs shape
  have ownerValid := List.all_eq_true.mp valid owner (List.getElem_mem outputBound)
  simp only [okind,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at ownerValid
  refine ⟨owner,mapped_unique_owner mapping (List.getElem_mem outputBound) hit,?_,?_,?_⟩
  · rw [flags,kinds.2]; decide
  · dsimp only [width] at covered ⊢
    rw [ofile] at ownerValid
    omega
  · rw [oo,oa]; simp [backing]

theorem action_protection
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (action : GapProgramAction.rows rx rw relro ri wi li di (requestedPoolSize before mode path)
      (requestedDynamicSize before mode path) (sourceBacking true source before mode path rw relro wi li)
      before.image.programs = .ok programs)
    (observed : InsertionContext.observe source before watch = .ok context)
    (poolNoWrap : rx.address.val+rx.fileSize.val+requestedPoolSize before mode path ≤ 2^64)
    (budget : sourceBacking true source before mode path rw relro wi li ≤ rw.address.val % 4096) :
    GapInsertion.protectionReadback programs relro := by
  let backing := sourceBacking true source before mode path rw relro wi li
  let width := requestedDynamicSize before mode path
  obtain ⟨_,_,d,one,off,addr,file,mem⟩ := GapProgramAction.action_geometry c action poolNoWrap
  have related := List.mapM_eq_ok_iff_forall₂.mp action
  obtain ⟨d',one',flag⟩ := GapProgramAction.selected_relation
    (related.imp (fun _ _ h => GapProgramAction.row_permissions h)) c.dynamicSelected
  have same := (List.cons.inj (one'.symm.trans one)).1
  subst d'
  have writeBit : d.flags.val.testBit 1 = true := by
    rw [flag]
    exact source_selected_dynamic_writable c.dynamicSelected observed
  obtain ⟨r,relroOnly,rStart,rSize⟩ := GapProgramAction.action_relro c action
  have aff := c.affine
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at aff
  have startEq : relro.address.val = rw.address.val := aff.1.2
  have room : backing ≤ rw.address.val := aff.1.1.1.1.2
  have coverage := PageRehome.source_covers_chosen_table c observed
  change PageRehome.tableCovered rw.address.val relro.memorySize.val width backing at coverage
  refine ⟨d,r,one,relroOnly,?_,Fin.ext (file.trans mem.symm),writeBit,?_,?_,?_⟩
  · rw [mem]; exact GapSourceGeometry.dynamicPositive
  · rw [addr,mem,off]
    exact action_preseal c action poolNoWrap
  · rw [rStart,rSize,startEq,addr,mem]
    exact coverage.1
  · intro page member
    rw [rStart,rSize,startEq,addr,mem]
    refine ⟨?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl
      · exact coverage.2.1
      · exact coverage.2.2.1
      · exact coverage.2.2.2
    · exact (PageRehome.same_protection_coordinates room).mpr budget page member

theorem construct_protection_readback
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (geometry : FullTableSourceGeometry.geometry? true source before mode path rx rw relro
      ri wi li di sym got ss ps = true)
    (observed : InsertionContext.observe source before watch = .ok context)
    (poolNoWrap : rx.address.val+rx.fileSize.val+requestedPoolSize before mode path ≤ 2^64)
    (budget : sourceBacking true source before mode path rw relro wi li ≤ rw.address.val % 4096) :
    ∃ target programs, TypedGapInsertion.constructWithReuse true source before mode path = .ok target ∧
      runtimeHeader target = .ok (before.image.order,before.image.header) ∧
      readPrograms target before.image.order before.image.header = .ok programs ∧
      GapInsertion.protectionReadback programs relro := by
  obtain ⟨writes,programs,scheduled,action,phtEq⟩ := schedule_success c
  obtain ⟨other,equation,start,separate⟩ := FullTableSourceGeometry.numeric_schedule c geometry
  have same : other = writes := Except.ok.inj (equation.symm.trans scheduled)
  subst other
  have clear : tableClear before writes = true := by
    simp only [tableClear,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    exact ⟨start,separate⟩
  have count : programs.length = before.image.programs.length := by
    have rel := (List.mapM_eq_ok_iff_forall₂.mp action).length_eq
    simpa only [List.length_zipIdx] using rel.symm
  obtain ⟨header,readback⟩ := full_table before writes programs count phtEq clear
  exact ⟨writes.emit source,programs,emit_of_schedule before scheduled,header,readback,
    action_protection c action observed poolNoWrap budget⟩
end ElfDenotation.TypedGapInsertion
