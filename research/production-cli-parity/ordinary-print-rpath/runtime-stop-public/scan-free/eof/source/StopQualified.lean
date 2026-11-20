import StopStep
import StopTrailer
import FinalUseful
import RuntimeStopRelocations
import FilterValidation
import StopCache
import RemoveCommand
namespace Patchelf.Research.StopQualified
open Patchelf.Elf Patchelf.CLI ClassView StoredNeeded RuntimePathStop
open Patchelf.Research.GeneralRemoval

/-- Original file observations and arithmetic support for native AArch64 fallback removal. -/
structure Resources (src : ByteArray) (pe : ParsedElf) (r : Read) : Prop where
  parsed : parse src = .ok pe
  reading : read src = .ok r
  prior : (StoredRunpath.read src).isOk = false
  native : (src[4]? == some 1 || src[5]? == some 2) = false
  notX86 : (src[18]? == some 62) = false
  notMips : linuxMips32 src = false
  names : commandSectionNames pe.elf = .ok ()
  kind : pe.elf.header.objType = 3
  named : ((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any
    (·.type == Layout.ShType.SHT_NOBITS) = false
  runpath : (Run.dynStrings pe.elf .runpath).isOk = true
  rpath : (Run.dynStrings pe.elf .rpath).isOk = true
  noOwner : pe.elf.findIdxByName ResolutionCache.sectionName.toUTF8 = none
  noNotes : r.head.v.runtimeCacheNotes src = .ok []
  present : r.rows.all DynamicRows.retained = false
  licensed : Licensed src (r.words src) (r.frame src)
  relocations : (relocationResources reading).isOk = true
  namedModel : (validationModel src r).isOk = true
  records : Licensed src (r.words src) (recordFrame pe.elf.header)
  pathReaders : pathProgramReads src pe.elf = #[]
  trailer : StopTrailer.Available src pe.elf (FileTrailer.split src pe.elf) (r.words src)

theorem exists_ok {x : Except ε α} (h : x.isOk = true) : ∃ y, x = .ok y := by
  cases x with
  | ok y => exact ⟨y,rfl⟩
  | error _ => contradiction

private theorem marked_error {a : Except String α} (h : a = .error e) : marked a = .error e := by cases h; rfl

theorem old_error (missing : (StoredRunpath.read src).isOk = false) :
    ∃ e, StoredRunpath.removePreferred src = .error e := by
  cases haveRead : StoredRunpath.read src with
  | ok val => rw [haveRead] at missing; contradiction
  | error err =>
    exact ⟨err, by rw [StoredRunpath.removePreferred,marked_error haveRead]; rfl⟩

theorem computed (reading : read src = .ok r) (present : r.rows.all DynamicRows.retained = false)
    (license : Licensed src (r.words src) (r.frame src)) :
    remove src = .ok (emit src (r.words src)) ∧
    read (emit src (r.words src)) = .ok {r with rows := r.rows.filter DynamicRows.retained} ∧
    (emit src (r.words src) == src) = false := by
  obtain ⟨out,remove,freshly,_⟩ := useful_remove_again reading (Or.inr license)
  have emitted : out = emit src (r.words src) := by
    unfold RuntimePathStop.remove at remove
    rw [reading] at remove
    change (if r.rows.all DynamicRows.retained then _ else _) = _ at remove
    rw [if_neg (by simpa only [present] using Bool.false_ne_true)] at remove
    change (if Licensed src (r.words src) (r.frame src) then _ else _) = _ at remove
    rw [if_pos license] at remove
    exact (Except.ok.inj remove).symm
  subst out
  have different : ((emit src (r.words src)) == src) = false := by
    apply Bool.eq_false_iff.mpr
    intro eq
    have same : emit src (r.words src) = src := by
      generalize emit src (r.words src) = x at eq ⊢
      cases x with | mk x =>
        cases src with | mk y =>
          exact congrArg ByteArray.mk (beq_iff_eq.mp (show (x == y) = true from eq))
    rw [same,reading] at freshly
    have sr := congrArg Read.rows (Except.ok.inj freshly)
    have all := List.filter_eq_self.mp sr.symm
    have bad := List.all_eq_true.mpr all
    simp [present] at bad
  exact ⟨remove,freshly,different⟩

theorem publish (s : Resources src pe r) (dest : String) (path : System.FilePath)
    (w₀ w₁ : Void IO.RealWorld) (opened : IO.FS.readBinFile path w₀ = .ok src w₁) :
    flagFile (request dest) (opts dest) path w₀ = output dest (emit src (r.words src)) w₁ ∧
    read (emit src (r.words src)) = .ok {r with rows := r.rows.filter DynamicRows.retained} := by
  obtain ⟨remove,freshly,different⟩ := computed s.reading s.present s.licensed
  obtain ⟨new,newParse,header,programs,sections⟩ := parsed_records r s.parsed s.records s.namedModel
  have ownership := StopTrailer.ownership_of_records header programs sections
  have trailer := StopTrailer.restore_fixed s.trailer new newParse ownership
  have stepped := StopStep.lifted _ _ _ _ s.parsed newParse s.pathReaders (retains_relocations s.reading s.relocations)
  obtain ⟨a,b,oldOS,newOS,both,_⟩ := payloads_ready s.reading s.licensed
  obtain ⟨why,first⟩ := old_error s.prior
  obtain ⟨_,runpath⟩ := exists_ok s.runpath
  obtain ⟨_,rpath⟩ := exists_ok s.rpath
  let out := emit src (r.words src)
  let next : ProgramEditSource := ⟨out,new,#[],none⟩
  have okKind : ¬(pe.elf.header.objType ≠ 2 ∧ pe.elf.header.objType ≠ 3) := fun h => h.2 s.kind
  have noFrames (f : NoteFrame) (h : (none : Option NoteFrame) = some f) : f.check out = .ok () := by cases h
  exact ⟨GeneralRemoval.publish dest path src src out out pe next none w₀ w₁ opened first s.native s.notX86
    s.notMips s.parsed s.names okKind s.trailer.full s.named runpath rpath
    (cache_prepared s.reading s.noOwner s.noNotes).2 remove different stepped trailer noFrames
    (emitted_valid r s.namedModel) ⟨a,b,oldOS,newOS,both⟩,freshly⟩
end Patchelf.Research.StopQualified
#print axioms Patchelf.Research.StopQualified.publish
