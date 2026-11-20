import SameCommand
open Patchelf Patchelf.Elf ClassView MappedPathSet Patchelf.CLI Patchelf.Research.FreshPath
namespace OriginalComparison.ForceCLI
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def IdentityPub (text dest file : String) (src : ByteArray) : Prop :=
  ∃ next : Bool → ByteArray → IO Unit,
    (∀ dbg, flagFile (args text.toUTF8 dest #[file]) (singleOptions dest dbg) ⟨file⟩ =
      (IO.FS.readBinFile ⟨file⟩ >>= next dbg)) ∧
    runFlags ["--force-rpath","--set-rpath",text,"--output",dest,file] true =
      runOne file (fun dbg bytes => if bytes = src then output ⟨dest⟩ src else next dbg bytes)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
attribute [local irreducible] normalize setMeaning pathNameSource policies PathVersionNeeds.check
theorem samePublic (n : Nominal src text.toUTF8) (dest file : String) (lit : Literal text dest file)
    (ready : OccurrenceReady n.roles text.toUTF8)
    (cls : src[4]? = some 2) (little : src[5]? = some 1) (machine : src[18]? = some 183)
    (has : hasRequestRole n.roles text.toUTF8 = true)
    (meaning : normalize n.roles.meaning = setMeaning n.roles.meaning text.toUTF8 true) :
    IdentityPub text dest file src := by
  have checked : MappedPathSet.check src n.roles text.toUTF8 true src = .ok src := by
    have self : (normalize n.roles.meaning == setMeaning n.roles.meaning text.toUTF8 true) = true := beq_iff_eq.mpr meaning
    simp only [MappedPathSet.check,n.see,has,need,checkElected,self,beq_self_eq_true,if_true,
      Bool.false_eq_true,if_false,retainChanged,PathVersionNeeds.check_identity,bind,Except.bind,pure,Except.pure]
  obtain ⟨elected,goal,effect⟩ := ready.facts n.see checked
  obtain ⟨raw,path,name,named,help,short,version,replace,sw,op⟩ := lit
  apply run_single _ _ _ _ _ _ _ rfl named (ForceArgs.parsed text dest file raw path name help short version replace sw op)
  intro dbg w w' read
  let opts := singleOptions dest dbg
  have native : (src[4]? == some 1 || src[5]? == some 2) = false := by rw [cls,little]; rfl
  have lower := preferred _ dest #[file] opts ⟨file⟩ src src n.roles native n.see (n.ordinary dest #[file] dbg) effect w w' read
  have pub := identityPublish _ dest #[file] ⟨file⟩ opts src n.roles cls little machine ready.plain elected has n.see
    (goal.trans (congrArg Except.ok meaning.symm))
  exact lower.trans (congrFun pub w')

def identityCommand (src : ByteArray) (text dest file : String) : Except String (PLift (IdentityPub text dest file src)) := do
  let n ← nominal src text.toUTF8
  let ⟨ready⟩ ← occurrenceReady n.roles text.toUTF8
  let _ : Decidable (Literal text dest file) := by unfold Literal; infer_instance
  if lit : Literal text dest file then
    if h : src[4]? = some 2 ∧ src[5]? = some 1 ∧ src[18]? = some 183 ∧
        hasRequestRole n.roles text.toUTF8 = true ∧
        (normalize n.roles.meaning == setMeaning n.roles.meaning text.toUTF8 true) = true then
      return ⟨samePublic n dest file lit ready h.1 h.2.1 h.2.2.1 h.2.2.2.1 (beq_iff_eq.mp h.2.2.2.2)⟩
    else throw "original linked and mapped path meaning must already satisfy forced RPATH"
  else throw "expected literal path, destination and source"

end OriginalComparison.ForceCLI
#print axioms OriginalComparison.ForceCLI.identityCommand
