import SonameProjection
import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open Patchelf.Research.Soname
namespace Patchelf.CLI.ForeignPair

def pathStep (path : ByteArray) (force : Bool) (r : Refs) := r.push (if force then 15 else 29,path)
def both (path name : ByteArray) (force : Bool) (r : Refs) := addedDynamicStrings [name] (pathStep path force r)

structure Source (src path name : ByteArray) (force : Bool) where
  v : View
  selected : view src = .ok v
  first : Words
  last : Words
  frame : List Span
  planned : storedPathAddPlan src path name force = .ok (first,last,frame)
  firstLicensed : Licensed src first frame
  lastLicensed : Licensed src last frame
  middle : ActionReadback v src first (pathStep path force)
  final : ActionReadback v src last (both path name force)
  agrees : checkPathRoleRequest middle.before (middle.before.map (pathStep path force)) (some (if force then 15 else 29,path)) [] = .ok ()

def qualify (src path name : ByteArray) (force : Bool) : Except String (Source src path name force) := do
  let ⟨v,hs⟩ ← marked (view src)
  let ⟨⟨first,last,frame⟩,hp⟩ ← marked (storedPathAddPlan src path name force)
  let ⟨hf⟩ ← demand (Licensed src first frame) "middle assignment conflicts"
  let ⟨hl⟩ ← demand (Licensed src last frame) "final assignment conflicts"
  let m ← qualifyAction v src first (pathStep path force) (·+1) hs
  let e ← qualifyAction v src last (both path name force) (·+2) hs
  let ⟨(),ha⟩ ← marked (checkPathRoleRequest m.before (m.before.map (pathStep path force)) (some (if force then 15 else 29,path)) [])
  return ⟨v,hs,first,last,frame,hp,hf,hl,m,e,ha⟩

theorem stages (s : Source src path name force) :
    storedPathAddition src path [name] force = .ok (emit src s.first,emit src s.last) := by
  simp [storedPathAddition,s.planned,DynamicRows.write_useful s.firstLicensed,
    DynamicRows.write_useful s.lastLicensed,bind,Except.bind,pure,Except.pure]

theorem finalReads (s : Source src path name force) :
    s.v.stringRoles (emit src s.last) =
      .ok ((s.middle.before.map (pathStep path force)).map (addedDynamicStrings [name])) := by
  have h := Except.ok.inj (s.final.source.symm.trans s.middle.source)
  simpa [h,List.map_map,both,Function.comp_def] using s.final.target

def args (path name : ByteArray) (force : Bool) (dest : String) : FlagArgs :=
  {flags := if force then ["--force-rpath"] else [], values := [("--output",.inl dest),("--add-needed",.inr name),("--set-rpath",.inr path)]}

private theorem exceptPure (x : α) : (pure x : Except String α) = .ok x := rfl
private theorem ioLeft (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl
private theorem bindPure (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl

theorem reached (s : Source src path name force) (dest : String)
    (file : System.FilePath) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile file w₀ = .ok src w₁)
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true) :
    let opts : Options := {forceRpath := force, outputPath := some dest}
    flagFile (args path name force dest) opts file w₀ =
      (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
          publishPathOrNeeded (args path name force dest) opts file src (emit src s.last)
            (some ((s.middle.before.map (pathStep path force)).map (addedDynamicStrings [name])))) w₁ := by
  dsimp only
  unfold flagFile
  change EST.bind (IO.FS.readBinFile file) _ w₀ = _
  simp only [EST.bind,read]
  cases force <;> have agree := s.agrees <;> dsimp at agree <;> simp [args,FlagArgs.has,FlagArgs.bytesValue,FlagArgs.byteStrings,FlagArgs.pathValue,
    List.lookup,foreign,Except.toOption,exceptPure,stages s,s.selected,s.middle.targetView,s.middle.source,
    s.middle.target,agree,IO.ofExcept,ioLeft,bindPure]

theorem useful (h : (qualify src path name force).isOk = true) :
    ∃ s : Source src path name force, qualify src path name force = .ok s ∧
      storedPathAddition src path [name] force = .ok (emit src s.first,emit src s.last) ∧
      s.v.stringRoles (emit src s.first) = .ok (s.middle.before.map (pathStep path force)) ∧
      s.v.stringRoles (emit src s.last) =
        .ok ((s.middle.before.map (pathStep path force)).map (addedDynamicStrings [name])) := by
  cases eq : qualify src path name force with
  | ok s => exact ⟨s,rfl,stages s,s.middle.target,finalReads s⟩
  | error _ => simp [eq,Except.isOk,Except.toBool] at h

#print axioms useful
#print axioms reached
#print axioms finalReads
end Patchelf.CLI.ForeignPair
