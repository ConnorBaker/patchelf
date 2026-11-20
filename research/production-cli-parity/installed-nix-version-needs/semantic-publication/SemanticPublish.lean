import ModePublication
open Patchelf Patchelf.Elf ClassView StoredNeeded MappedPathSet CLI
namespace OriginalComparison.ForceCLI

/-- One existing publication. A successful class route can produce its real trace
before checking the destination and publishing. -/
def sendPath (classTrace : Bool) (src bytes : ByteArray) (dest : String) : IO Unit := do
  if classTrace then Log.debug "using class-indexed DYNAMIC path realization"
  output ⟨dest⟩ bytes
  warning src bytes

/-- The elected observations apply to the bytes passed to the write. The same
input read and failure handler remain in the real process envelope. -/
def PublishesWhere (text dest file : String) (src : ByteArray) (force : Bool)
    (classTrace : Bool → Bool) (P : ByteArray → Prop) : Prop :=
  ∃ bs : Bool → {b // P b}, ∃ next : Bool → ByteArray → IO Unit,
    (∀ dbg, flagFile (args text.toUTF8 dest #[file] force) (singleOptions dest dbg force) ⟨file⟩ =
      (IO.FS.readBinFile ⟨file⟩ >>= next dbg)) ∧
    runFlags (ForceArgs.argv text dest file force) true =
      runOne file (fun dbg bytes => if bytes = src then sendPath (classTrace dbg) src (bs dbg).val dest else next dbg bytes)

theorem Publishes.weaken {text dest file : String} {src out : ByteArray} {force : Bool}
    (exactBytes : Publishes text dest file src out force) (effect : P out) :
    PublishesWhere text dest file src force (fun _ => false) P := by
  obtain ⟨next,reads,run⟩ := exactBytes
  exact ⟨fun _ => ⟨out,effect⟩,next,reads,run⟩

theorem publishesWhereOfPhases {text dest file : String} {src : ByteArray} {force : Bool}
    (lit : Literal text dest file) (classTrace : Bool → Bool) (b : Bool → ByteArray) (effect : ∀ dbg, P (b dbg))
    (phase : ∀ dbg w w', IO.FS.readBinFile ⟨file⟩ w = .ok src w' →
      flagFile (args text.toUTF8 dest #[file] force) (singleOptions dest dbg force) ⟨file⟩ w =
        sendPath (classTrace dbg) src (b dbg) dest w') :
    PublishesWhere text dest file src force classTrace P := by
  obtain ⟨raw,path,name,named,help,short,version,replace,sw,op⟩ := lit
  have parseArgs := ForceArgs.parsed text dest file raw path name help short version replace sw op force
  refine ⟨fun dbg => ⟨b dbg,effect dbg⟩,?_⟩
  exact run_single _ true _ src dest file _ force (by cases force <;> rfl) named parseArgs phase

theorem PublishesWhere.map {P Q : ByteArray → Prop} (h : PublishesWhere text dest file src force trace P)
    (project : ∀ out, P out → Q out) : PublishesWhere text dest file src force trace Q := by
  obtain ⟨bs,next,reads,run⟩ := h
  exact ⟨fun dbg => ⟨(bs dbg).val,project _ (bs dbg).property⟩,next,reads,run⟩

/-- Re-elect the path and policy on each written image. Raw bytes outside those
observations can differ across process environments. -/
def observedPath (src : ByteArray) (s : PathNameSource) (text : ByteArray)
    (force : Bool) (out : ByteArray) : Prop :=
  ∃ t, pathNameSource out = .ok (some t) ∧ normalize t.meaning = setMeaning s.meaning text force ∧
    (policies t == policies s) = true ∧ PathVersionNeeds.check src s out t = .ok ()

theorem check_to_observed (h : MappedPathSet.check src s text force out = .ok out) :
    observedPath src s text force out := by
  obtain ⟨_,t,read,meaning,policy,versions⟩ := check_observed h
  exact ⟨t,read,eq_of_beq meaning,policy,versions⟩

/-- The existing exact-output source qualification already derives its checked
effect. This projection makes no new destination check. -/
def checkedCommand (src : ByteArray) (text dest file : String) (force : Bool) :
    Except String ((s : PathNameSource) × PLift (pathNameSource src = .ok (some s) ∧
      PublishesWhere text dest file src force (fun _ => false)
        (observedPath src s text.toUTF8 force))) := do
  let ⟨f,⟨writes⟩⟩ ← originalCommand src text dest file force
  return ⟨f.roles,⟨f.see,writes.weaken (check_to_observed f.check)⟩⟩
end OriginalComparison.ForceCLI
#print axioms OriginalComparison.ForceCLI.checkedCommand
#print axioms OriginalComparison.ForceCLI.publishesWhereOfPhases
