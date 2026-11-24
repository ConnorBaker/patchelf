import OneInput
import PathConstruction
open Editor Dynamic Header CommandLaw FileReading
open private Command Word Word.text Word.bytes options fileEdit withHeader argument afterInterpreterPrint from Main

namespace Wheel
def args (file old new path : String) := ["--replace-needed",old,new,"--force-rpath","--set-rpath",path,file]
def config (file : String) (old new path : ByteArray) (debug := false) :=
  fileCommand (some file) false none false {} debug false none (some path) [(old,new)] true

theorem parsed (file old new path : String) (plain : file.startsWith "-" = false) (literal : path.startsWith "@" = false) :
    textOptions start (args file old new path) = pure (some (config file old.toUTF8 new.toUTF8 path.toUTF8)) := by
  simp only [textOptions,args,List.map_cons,List.map_nil]
  unfold start config fileCommand
  rw [options,options,options]
  simp only [argument,literal,Bool.false_eq_true,ite_false,pure_bind]
  rw [options]
  · simp [options,Option.toArray,Word.bytes]
  all_goals intros; cases (by assumption : Word.text file = _); revert plain; decide +kernel

def selected (ns : Dynamic.Names) (tag : Nat) := ns.filterMap fun (t,s) => if t == tag then some s else none
theorem selected_runpath (runpath : selected ns 29 = [original]) : ns.lookup 29 = some original := by
  rw [List.lookup_eq_findSome?, ← List.head?_filterMap]
  simpa only [selected,beq_iff_eq,eq_comm (a := (29 : Nat)),List.head?_cons] using congrArg List.head? runpath

def afterPath (src mid old new path : ByteArray) : IO (Option ByteArray) := do
  let request := replaceNeeded [(old,new)]
  let out ← IO.ofExcept (ResolutionCache.edit mid (fun _ => return (← observe mid).any (invalidatesName request))
    (edit · request))
  unless (← IO.ofExcept (printPath? out)) == some path do throw (IO.userError "emitted named path differs")
  return if out != src then some out else none

theorem changed (file : String) (old new path : ByteArray) {src mid original ns}
    (header : check src = .ok ()) (cache : cacheMarker src = false)
    (roots : pathNames? src true = .ok (some ns)) (runpath : selected ns 29 = [original]) (noLegacy : selected ns 15 = [])
    (stage : edit src (setSearchPath true path) = .ok mid) :
    fileEdit src (config file old new path) = afterPath src mid old new path := by
  dsimp only [selected] at runpath noLegacy
  have active := selected_runpath runpath
  simp [-List.getLast?_filterMap,-beq_iff_eq,fileEdit,withHeader,config,fileCommand,afterInterpreterPrint,header,roots,active,runpath,noLegacy,stage,afterPath,
    ResolutionCache.edit,cache,IO.ofExcept,show ByteArray.empty.isEmpty = true from rfl]

def publication (file : String) (remaining : IO (Option ByteArray)) : IO UInt32 :=
  fileErrors do
    if let some out ← remaining then writeOutput file out
    return 0

theorem file (file old new path : String) (src mid : ByteArray)
    (plain : file.startsWith "-" = false) (literal : path.startsWith "@" = false)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env) (read : IO.FS.readBinFile file env = .ok src wr)
    (changeAt : fileEdit src (config file old.toUTF8 new.toUTF8 path.toUTF8) = afterPath src mid old.toUTF8 new.toUTF8 path.toUTF8) :
    mainBytes ((args file old new path).map String.toUTF8) w =
      publication file (afterPath src mid old.toUTF8 new.toUTF8 path.toUTF8) wr := by
  rw [mainBytes_text,singleCommand _ rfl file false false none {} false none (some path.toUTF8) (parsed file old new path plain literal)]
  unfold config at changeAt
  simp only [String.toUTF8] at changeAt
  simp [fileAction,fileErrors,publication,bindIO,catchIO,readFileMode_quiet quiet read,changeAt]

  cases afterPath src mid old.toByteArray new.toByteArray path.toByteArray wr with
  | error => rfl
  | ok value state => cases value <;> rfl

def first (src : ByteArray) (file old new path : String) :
    Option {ws : Header.Writes // (∀ page, edit src (setSearchPath true path.toUTF8) page = .ok (emit src ws)) ∧
      ∀ w env wr, file.startsWith "-" = false → path.startsWith "@" = false →
      (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → IO.FS.readBinFile file env = .ok src wr →
      mainBytes ((args file old new path).map String.toUTF8) w =
        publication file (afterPath src (emit src ws) old.toUTF8 new.toUTF8 path.toUTF8) wr} := do
  let ⟨ws,stage⟩ ← FitPath.certify src (setSearchPath true path.toUTF8) 15
  let ⟨some ns,root⟩ ← (witness (pathNames? src true)).toOption | none
  let [original] := selected ns 29 | none
  let ⟨run,legacy⟩ ← verified (selected ns 29 = [original] ∧ selected ns 15 = [])
  let ⟨head,free⟩ ← verified ((Header.check src).toOption = some () ∧ cacheMarker src = false)
  have done := changed file old.toUTF8 new.toUTF8 path.toUTF8 (okOfSome head) free root run legacy (stage none)
  return ⟨ws,stage,fun _ _ _ hp hl hq hr => Wheel.file file old new path src _ hp hl hq hr done⟩
end Wheel
