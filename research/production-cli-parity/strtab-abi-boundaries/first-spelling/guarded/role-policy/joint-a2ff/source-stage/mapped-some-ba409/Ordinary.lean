import Useful
import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ClassView.MappedPathSet Patchelf.CLI FirstStage
namespace ChangedRole

def write (opts : Options) (st : FlagFileState) (path : ByteArray) (page : Option Nat) : Except String ByteArray := do
  match ← (flagPathResult {opts with pageSize := page} st path).mapError CliError.message with
  | .bytes bytes => return bytes
  | _ => throw "expected search-path bytes"

def Ordinary (opts : Options) (src path : ByteArray) : Prop :=
  ∃ pe before target out, parse src = .ok pe ∧ pathNameSource src = .ok (some before) ∧
    PathOccurrences.evidence src path opts.forceRpath = .ok (.registered (some before)) ∧
    (∃ indices, ResolutionCache.prepareEdit src pe.elf = .ok (src,indices,none)) ∧
    src ≠ out ∧ pathNameSource out = .ok (some target) ∧ normalize target.meaning = setMeaning before.meaning path opts.forceRpath ∧
    ∀ st : FlagFileState, st.parsed = pe → st.bytes = src → st.notes = none →
      (PathOccurrences.Evidence.registered (some before)).place src path opts.forceRpath opts.pageSize
        (write opts st path) = .ok out

def ordinary (opts : Options) (src path : ByteArray) : Except String (PLift (Ordinary opts src path)) := do
  let ⟨done⟩ ← useful opts src path
  match hp : parse src, hs : pathNameSource src with
  | .ok pe,.ok (some before) =>
    let ⟨count⟩ ← requireFact "compound original path" (¬((pe.elf.dynamic.getD #[]).countP DynEntry.isRpathish > 1))
    let ⟨one⟩ ← requireFact "multiple elected roles" (PathOccurrences.multiple before = false ∧ before.worlds.isEmpty = true)
    let ⟨raw⟩ ← requireFact "counted suffix" (path.data.contains 0 = false)
    match cache : ResolutionCache.prepareEdit src pe.elf with
    | .error why => throw why
    | .ok (base,indices,frame) =>
      let ⟨same⟩ ← requireFact "Nix resolution cache changes input or notes" (base = src ∧ frame.isNone = true)
      return ⟨by
        obtain ⟨p,b,target,out,pt,orig,choose,chg,read,meaning⟩ := done
        rw [hp] at pt; cases Except.ok.inj pt
        rw [hs] at orig; cases Option.some.inj (Except.ok.inj orig)
        have evidence : PathOccurrences.evidence src path opts.forceRpath = .ok (.registered (some before)) := by
          simp [PathOccurrences.evidence,hs,List.isEmpty_iff.mp one.2,Bind.bind,Except.bind,Pure.pure,Except.pure]
        refine ⟨pe,before,target,out,hp,hs,evidence,⟨indices,by rw [cache,same.1,Option.isNone_iff_eq_none.mp same.2]⟩,chg,read,meaning,?_⟩
        intro st p0 orig0 notes
        have ordinaryEq : write opts st path opts.pageSize = candidate opts src path pe := by
          cases opts; simp [write,candidate,flagPathResult,notes,p0,orig0,count]; rfl
        have placed : (PathOccurrences.Evidence.registered (some before)).choose src path opts.forceRpath
            (write opts st path opts.pageSize) = .ok out := by
          have without : 0 ∉ path.data := by simpa using raw
          simpa [PathOccurrences.Evidence.choose,PathOccurrences.choose,one.1,chooseRawSet,without,ordinaryEq] using choose
        simp [PathOccurrences.Evidence.place,placed,Pure.pure,Except.pure]⟩
  | _,_ => throw "no acquired original"
end ChangedRole
#print axioms ChangedRole.ordinary
