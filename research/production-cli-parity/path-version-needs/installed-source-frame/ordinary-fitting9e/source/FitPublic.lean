import FitCheck
import Patchelf.CLI.PathOccurrences
open Patchelf.Elf ClassView StoredNeeded MappedPathSet Patchelf.Research Patchelf.CLI
namespace VersionSupport.Fitting
set_option maxRecDepth 4096
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
attribute [local irreducible] pathNameSource PathOccurrences.repairVersion checkElected cleanup
def ordinary (opts : Options) (src text : ByteArray) (e : ElfFile) : Except String ByteArray := do
  let .bytes out ← (replacePathRowsBytes opts src e text).mapError reprStr | throw "path edit has no byte result"
  return out

private def parseSource (src : ByteArray) : Except String {e : ElfFile // (parse src).map (·.elf) = .ok e} :=
  match _h : parse src with
  | .error _ => throw "source parse failed"
  | .ok t => pure ⟨t.elf,rfl⟩

def ordinaryPlace (src text : ByteArray) (opts : Options) :
    Except String {result : PathNameSource × ByteArray // let s := result.1; let out := result.2
      pathNameSource src = .ok (some s) ∧ src ≠ out ∧ VersionReads src out s ∧
      ∃ e, (parse src).map (·.elf) = .ok e ∧ replacePathRowsBytes opts src e text = .ok (.bytes out) ∧
        PathOccurrences.check src s text opts.forceRpath out = .ok out ∧
        ∀ page, (do let acq ← PathOccurrences.evidence src text opts.forceRpath
                    let dst ← acq.place src text opts.forceRpath page (fun _ => ordinary opts src text e)
                    PathOccurrences.check src s text opts.forceRpath dst) = .ok out} := do
  let e ← parseSource src
  let ⟨(s,out),seen,written,ch,neq,version⟩ ← checked src text e.val opts
  let ⟨outside⟩ ← Soname.demand (bounded s = false) "requires large original pool"
  let ⟨single⟩ ← Soname.demand (PathOccurrences.multiple s = false) "multiple original paths"
  let ⟨plain⟩ ← Soname.demand (text.data.contains 0 = false) "requires ordinary path"
  let ⟨vis⟩ ← Soname.demand (InterpSection.visible text = text) "requires full visible path"
  let bad := fun (r : PathNameRole) => r.strings.any fun (tag,spelling) => pathTag tag && spelling.isNone
  let ⟨valid⟩ ← Soname.demand (s.worlds.any (fun (_,rs) => rs.any bad) = false) "unreadable original path role"
  let ⟨changes⟩ ← Soname.demand ((normalize s.meaning == setMeaning s.meaning text opts.forceRpath) = false) "unchanged path"
  return ⟨(s,out),seen,neq,version,e.val,e.property,written,by
    obtain ⟨_,target,read,_,_,_⟩ := check_observed ch
    have present : hasRequestRole s text = true := by
      cases p : hasRequestRole s text with
      | true => rfl
      | false => simp [check,p,need,bind,Except.bind] at ch
    have elected : PathOccurrences.evidence src text opts.forceRpath = .ok (.registered (some s)) := by
      unfold PathOccurrences.evidence
      simp only [seen,Option.any]
      change (if s.worlds.any (fun w => w.2.any bad) && _ then _ else _) = _
      rw [valid]; rfl
    have asBytes : ordinary opts src text e.val = .ok out := by simp [ordinary,written,Except.mapError,bind,Except.bind,pure,Except.pure]
    have left := ch
    simp only [check,present,need,ite_true,read,bind,Except.bind,pure,Except.pure] at left
    have outer : PathOccurrences.check src s text opts.forceRpath out = .ok out := by
      simp only [PathOccurrences.check,read,single,vis,plain,left,PathOccurrences.checkCounted,bind,Except.bind,pure,Except.pure,Bool.not_false,ite_true]
    have clean : cleanup src s out = .ok out := by
      unfold cleanup
      simp [read,outside,bind,Except.bind,pure,Except.pure]
    have done : finish src s text opts.forceRpath out (some (PathOccurrences.repairVersion src s text opts.forceRpath)) = .ok out := by
      simp only [finish,clean,Except.toOption,Option.getD,ch,pure,Except.pure]
    have choose : PathOccurrences.choose src (some s) text opts.forceRpath (ordinary opts src text e.val) = .ok out := by
      cases initial : check src s text opts.forceRpath src with
      | ok b =>
        obtain ⟨_,t,h,semantic,_,_⟩ := check_observed initial
        obtain rfl := Option.some.inj (Except.ok.inj (h.symm.trans seen))
        simp [changes] at semantic
      | error err =>
        simp only [PathOccurrences.choose,single,plain,Bool.not_false,Bool.false_eq_true,if_false,if_true,chooseSet,
          initial,asBytes,bind,Except.bind,done,pure,Except.pure]
    exact ⟨outer,fun page => by
      simp only [elected,PathOccurrences.Evidence.place,PathOccurrences.Evidence.choose,choose,outer,bind,Except.bind,pure,Except.pure]⟩⟩
end VersionSupport.Fitting
#print axioms VersionSupport.Fitting.ordinaryPlace
