import ReplacePublic
import EditWord
open Patchelf Elf CLI ClassView OrderedAdd StoredNeeded NeededReplacement MappedRequirements I386Image
namespace ReplaceSource
set_option linter.unusedSimpArgs false
set_option smartUnfolding false
set_option maxHeartbeats 1200000
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
private theorem preferred {src dst : ByteArray} {ps : List Names} {page : Nat}
    (run : foreignReplaceWithSpelling src ps page=.ok dst)
    (cb : ∀ f,providerCheck? src ps=some f → f dst=.ok ()) :
    checkedProvider src ps page=.ok dst := by
  unfold checkedProvider
  cases h : providerCheck? src ps with
  | none => simp [run,pure,Except.pure,bind,Except.bind]
  | some f => simp [run,cb f h,pure,Except.pure,bind,Except.bind]
private theorem immediate {src out : ByteArray} {q : Span} {edit : DependencyEdit}
    (enrolled : dependencyCursor src=some q) (read : dependencyReadings src q=.ok before)
    (target : dependencyReadings out q=.ok (before.map edit.apply)) :
    ∃ meaning,checkedDependencyEdit src out edit=.ok ⟨out,meaning⟩ := by
  have choose : ∃ meaning,editCursor src out edit=.ok ⟨out,meaning⟩ := by
    unfold editCursor
    split
    next e => simp [enrolled] at e
    rename_i a selected
    have eq := Option.some.inj (enrolled.symm.trans selected); subst a
    simp only [CompiledDependencies.witness read,CompiledDependencies.witness target,pure_bind,demand,dif_pos,bind,Except.bind,pure,Except.pure]
    exact ⟨by intro r h; obtain rfl := Option.some.inj (h.symm.trans enrolled); exact ⟨before,read,target⟩,trivial⟩
  obtain ⟨m,e⟩ := choose
  exact ⟨m,by simp [checkedDependencyEdit,e,pure,Except.pure,bind,Except.bind]⟩

/-- Source resources for a request whose registered consumers all keep their original bytes. -/
def unchanged (src old name : ByteArray) : Except String {out // out=src ∧
    DependencyMeaning src out (.request [] [] [(old,name)]) ∧
    Effect src out [(old,name)] ∧ ∀ (opts : Options) file io next,
      IO.FS.readBinFile file io=.ok src next →
      flagFile (bare old name) opts file io=CompiledDependencies.writeOutput (opts.outputPath.getD file) out next} := do
  let ps := [(old,name)]
  let one ← stored src ps
  let ⟨whole⟩ ← demand (Licensed src one.words [⟨0,src.size⟩]) "request changes an original field"
  have bytes : emit src one.words=src := by
    have h := emit_read whole (by simp : (Span.mk 0 src.size) ∈ [⟨0,src.size⟩])
    change (emit src one.words).extract 0 (0+src.size)=src.extract 0 (0+src.size) at h
    rw [Nat.zero_add,←show (emit src one.words).size=src.size from emit_size, ByteArray.extract_zero_size,emit_size,ByteArray.extract_zero_size] at h
    exact h
  let ⟨o,elect⟩ ← getRead (MappedRequirements.elect src)
  let some s := o | throw "outside mapped i386"
  let ⟨same⟩ ← demand ((s.meaning ps==s.meaning [])=true) "mapped provider action is not an identity"
  let ⟨header⟩ ← demand (src[4]?=some 1 ∧ src[5]?=some 1 ∧ linuxMips32 src=false) "expected ELF32 little endian"
  let checkSelf (f : ByteArray → Except String Unit) := getRead (f src)
  let cb : Except String (PLift (∀ f,providerCheck? src ps=some f → f src=.ok ())) := do
    match providerCheck? src ps with
    | none => return ⟨fun _ hh => by cases hh⟩
    | some f =>
      let ⟨(),yes⟩ ← checkSelf f
      return ⟨fun g hg => by obtain rfl := Option.some.inj hg; exact yes⟩
  let ⟨good⟩ ← cb
  let ⟨q,selected⟩ ← takeOpt (dependencyCursor src) "unregistered fixed cursor"
  let ⟨all,seen⟩ ← getRead (dependencyReadings src q)
  let ⟨names⟩ ← demand (all=all.map (DependencyEdit.request [] [] ps).apply) "C client spellings change"
  let ⟨(_,ss),cache⟩ ← getRead ((noRuntimeCache src.size).run src)
  have op : retainForeignOperands src src=.ok () := by simp [retainForeignOperands,pure,Except.pure]
  have srun := foreignWith_stored (fallback:=fun source orig => do
    if let .ok out := replaceStoredOccurrences src ps source orig then return out
    originalSpelling src ps source orig) (page:=4096) elect (one.result.trans (congrArg Except.ok bytes)) op
    (by simp [checkElected,elect,same,need,bind,Except.bind,pure,Except.pure])
  have checked := preferred srun good
  have mid : ∃ m, checkedDependencyEdit src src (.request [] [] ps)=.ok ⟨src,m⟩ := immediate selected seen (seen.trans (congrArg Except.ok names))
  have effect : Effect src src ps := (congrArg (fun b => Effect src b ps) bytes).mp one.nominal
  return ⟨src,rfl,mid.choose,effect,by
    intro opts file io next read
    rw [bareReached opts file old name read header.1 checked]
    rw [barePublication opts file header.2.2 old name ⟨src,mid.choose⟩ mid.choose_spec ⟨ss,cache,cache⟩ op]⟩
end ReplaceSource
#print axioms ReplaceSource.unchanged
