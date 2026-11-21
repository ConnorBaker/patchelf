import Patchelf.Main
import Patchelf.Elf.PathRoleRequest
import FactorAction
open Patchelf Elf CLI ClassView
namespace Mixed
def names : List StoredNeeded.Names := [("libchoice.so".toUTF8,"VER_2".toUTF8)]
def args (force : Bool) : FlagArgs := {
  flags := if force then ["--force-rpath"] else []
  values := [("--set-rpath",.inr "$ORIGIN/a".toUTF8),("--output",.inl "dest")]
  replacements := names }

-- The source election has precedence only within the enrolled mix.
theorem source_packet {a : FlagArgs}
    (scope : (!a.replacements.isEmpty && ordinaryI386Set {a with replacements := []} src) = true)
    (source : i386Imports src = .ok before) :
    mixedI386Imports a src = some (replaceImportProviders a.replacements before) := by
  simp [mixedI386Imports,scope,source,Except.toOption]

-- Extract the actual successful reading, including its ordered roles.
theorem final_packet (h : checkI386Imports before out = .ok ()) :
    ∃ after, i386Imports out = .ok after ∧ (before == after) = true := by
  unfold checkI386Imports at h
  cases he : i386Imports out with
  | error e => simp [he,bind,Except.bind] at h
  | ok fresh =>
    refine ⟨fresh,rfl,?_⟩
    by_cases eq : (before == fresh) = true
    · exact eq
    · simp [he,bind,Except.bind,need,eq,throw] at h

theorem request_and_imports (elf32 : src[4]? = some 1) (little : src[5]? = some 1)
    (seen : view src = .ok v) (active : (v.i386Pages src).isSome = true)
    (paths : checkPathStringRoles src out req ps pathStringTag = .ok ())
    (imports : checkI386Imports (replaceImportProviders ps original) out = .ok ()) :
    RoleRequest src out req ps pathStringTag ∧ ∃ after, i386Imports out = .ok after ∧
      (replaceImportProviders ps original == after) = true :=
  ⟨(checkPathStringRoles_iff elf32 little seen active).mp paths,final_packet imports⟩

-- Both sides use the lookup with last matching source filename.
example (f : Format) (rs : List VersionReference.Requirement) (ps : List StoredNeeded.Names)
    (syms : ByteArray) (i raw : Nat) (allow : Bool) :
    VersionReference.binding f rs ps syms i raw allow =
      VersionReference.mapBinding (StoredNeeded.rename ps) (VersionReference.binding f rs [] syms i raw allow) :=
  VersionReference.binding_action ..

theorem publish_mixed (force : Bool) (opts : Options) (path : System.FilePath)
    (old : i386Imports src = .ok packet)
    (active : ordinaryI386Set {(args force) with replacements := []} src = true) :
    publishPathFile (args force) opts path src out = (do
      IO.ofExcept (publishedMipsRoles (args force) opts src out none)
      IO.ofExcept (checkI386Imports (replaceImportProviders names packet) out)
      publishFlagFile (args force) opts path src out none (enrolled := pathStringTag)
      if src != out then warnKeptSymbol src out) := by
  have standalone : (args force).ordinaryPathSet = false := by cases force <;> rfl
  have oldNone : ordinaryI386Imports (args force) src = none := by
    simp [ordinaryI386Imports,ordinaryI386Set,standalone]
  have hm := source_packet (src:=src) (a:=args force) (before:=packet)
      (by simpa only [show (!(args force).replacements.isEmpty) = true by rfl,Bool.true_and] using active) old
  have noRemove : ((args force).has "--remove-rpath" || ((args force).bytesValue "--remove-needed").isSome) = false := by cases force <;> rfl
  have requested : ((args force).pathValue "--set-rpath").isSome = true := rfl
  simp only [publishPathFile,standalone,noRemove,requested,Bool.false_and,Bool.and_true,
    Bool.false_eq_true,if_false,oldNone,Option.orElse,hm]
  rfl

/-- Keep cache selection, ordered relocation and operand checks, normal
    publication and warning in their actual execution order. -/
theorem publish_winner (force : Bool) (opts : Options) (path : System.FilePath)
    (old : i386Imports src = .ok packet)
    (active : ordinaryI386Set {(args force) with replacements := []} src = true) :
    publishPathOrNeeded (args force) opts path src candidate = (do
      let out ← IO.ofExcept (cachePublication src candidate fun _ => .error "")
      IO.ofExcept (retainRuntimeRelocations src out)
      IO.ofExcept (NeededReplacement.retainForeignOperands src out)
      IO.ofExcept (publishedMipsRoles (args force) opts src out none)
      IO.ofExcept (checkI386Imports (replaceImportProviders names packet) out)
      publishFlagFile (args force) opts path src out none (enrolled := pathStringTag)
      if src != out then warnKeptSymbol src out) := by
  have ed : (args force).editsSearchPath = true := by cases force <;> rfl
  have rn : (!(args force).replacements.isEmpty) = true := rfl
  simp only [publishPathOrNeeded,ed,rn,if_true,publish_mixed force opts path old active]

def probe : IO Unit := do
  let src ← IO.FS.readBinFile "../pkg/one"
  let before ← IO.ofExcept (i386Imports src)
  let some s ← IO.ofExcept (MappedRequirements.elect src) | throw <| IO.userError "no source"
  for (flag,file) in [(false,"default-a"),(true,"forced-a")] do
    let out ← IO.FS.readBinFile ("../" ++ file)
    let some packet := mixedI386Imports (args flag) src | throw <| IO.userError "not enrolled"
    let wanted := replaceImportProviders names before
    IO.ofExcept <| need (wanted == packet) "unbound original"
    let bad := out.set! 0x55e3 (out[0x55e3]! ^^^ 128)
    let actual := checkI386Imports packet
    let req := some ((if flag then 15 else 29),"$ORIGIN/a".toUTF8)
    for bytes in [out,bad] do
      IO.ofExcept <| checkPathStringRoles src bytes req names pathStringTag
    let old := MappedRequirements.checkElected (some s) bad names
    if !flag then IO.ofExcept old
    IO.ofExcept <| actual out
    IO.ofExcept <| need (!(actual bad).isOk) "hidden index flag escaped"
    IO.println s!"{file} source roles {before.length}, nine names ok both, old(original,bad) {old.isOk}, corrected(original,changed) {(actual bad).isOk}"
end Mixed
#eval Mixed.probe
