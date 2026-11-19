import PoolSlot
import PoolConstruction
namespace ElfDenotation.PoolSlot
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles RoleCore SharedDocument
open RequestedEffects StrippedRemoval DirectSlot SharedDynamicFormat RootDescriptionSignature.PoolConstruction

/-- Applicability uses an interpreted source string. The prefilter cannot exclude a real suffix,
even when its first character lies inside another string's bytes. -/
theorem choose_success {pool : PoolData} (index : Fin (256^8))
    (name : readText src pool.offset pool.size index.val=.ok text) :
    ∃ code, choose src pool text=.ok code := by
  have suffix := readText_suffix name
  have bound := suffixAt_bound suffix
  simp only [List.length_ofFn] at bound
  have inside : index.val < pool.size := by omega
  obtain ⟨tail,bytes⟩ := suffix
  have head := congrArg List.head? bytes
  have equal : src.byte (pool.offset+index.val)=text.val.headD 0 := by
    cases which : text.val with
    | nil => simpa [which,inside] using head
    | cons _ _ => simpa [which,inside] using head
  have hit : pathAt src pool text index.val=true := by simp [pathAt,equal,index.isLt,name,Except.toOption]
  unfold choose
  split
  next absent =>
    have missing := List.find?_eq_none.mp absent index.val (List.mem_range.mpr inside)
    simp [hit] at missing
  next i found => exact ⟨_,rfl⟩

private theorem attached {x : Except String α} (found : x=.ok a) :
    MonadAttach.attach x=.ok ⟨a,found⟩ := by cases found; rfl

/-- All resource checks are source-only, including the entire row's licensed write support. -/
theorem space_success (g : Room before next got) : ∃ s, space before=.ok s := by
  have paths : before.image.dynamic.rows.all (fun r => r.1.val != 15 && r.1.val != 29)=true := by
    simpa only [List.all_eq_true,Bool.and_eq_true,bne_iff_ne] using g.pathless
  have safe : (guardRanges before got.got).all (fun (s,n) =>
      n==0 || decide (Apart s n (position before before.image.dynamic.rows.length) 16))=true := by
    simpa only [List.all_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] using g.clear
  unfold space
  simp only [checkFact,dite_eq_left paths,dite_eq_left g.pt,dite_eq_left g.sh,attached g.following,
    dite_eq_left g.zero,attached g.gotRead,dite_eq_left safe,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨_,rfl⟩

theorem prepare_success (source : DirectBoundary.readBoundary src=.ok before) (g : Room before next got)
    (i : Fin (256^8)) (name : readText src before.image.dynamic.pool.offset before.image.dynamic.pool.size i.val=.ok text) :
    ∃ p, prepare src text=.ok p := by
  obtain ⟨s,slots⟩ := space_success g
  obtain ⟨c,code⟩ := choose_success i name
  simp only [prepare,attached source,slots,code,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨_,rfl⟩
end ElfDenotation.PoolSlot
