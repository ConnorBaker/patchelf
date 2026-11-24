import OneInput
import Editor.RetainedPath
open Editor CommandLaw
open private Command NameSet options argument change debugLine from Main
namespace Kept

private def selected (names : Dynamic.Names) (tag : Nat) :=
  names.filterMap fun x => if x.1 = tag then some x.2 else none

structure Result (src path : ByteArray) where
  out : ByteArray
  head : Header.check src = .ok ()
  pathRows : ∃ names, Dynamic.pathNames? src = .ok (some names) ∧ selected names 15 = [] ∧ selected names 29 = []
  nonempty : path.isEmpty = false
  wrote : RetainedPath.first src path = .ok out
  changed : (out == src) = false
  meaning : RetainedPath.Meaning src out path

def inspect (src path : ByteArray) : Option (Result src path) := do
  let ⟨(),head⟩ ← (Dynamic.witness (Header.check src)).toOption
  let ⟨p,hp⟩ ← (Dynamic.witness (Dynamic.pathNames? src)).toOption
  match hv : p with
  | none => none
  | some ns =>
    if old : (selected ns 15).isEmpty && (selected ns 29).isEmpty then
      let ⟨out,hs⟩ ← (Dynamic.witness (RetainedPath.checked src path none)).toOption
      if h : (out.val == src) = false ∧ path.isEmpty = false then
        return ⟨out.val,head,⟨ns,hp.trans (congrArg Except.ok hv),by simpa using old⟩,
          h.2,by rw [RetainedPath.first,hs]; rfl,h.1,out.property⟩
      else none
    else none

private theorem args (file path : String) (plain : file.startsWith "-" = false)
    (literal : path.startsWith "@" = false) :
    options start ["--no-clobber-old-sections","--set-rpath",path,file] =
    pure (some (fileCommand (some file) false none false {} false path.toUTF8)) := by
  unfold start fileCommand
  rw [options,options]
  simp only [argument,literal,Bool.false_eq_true,ite_false,pure_bind]
  rw [options]
  · simp [options,Option.toArray,plain,ByteArray.isEmpty]
  all_goals intros; subst file; revert plain; decide +kernel

theorem Result.publish (r : Result src path.toUTF8) (file : String) (plain : file.startsWith "-" = false)
    (literal : path.startsWith "@" = false)
    (read : ∀ d b t, readFileMode file w = .ok (d,b) t → b = src) :
    main ["--no-clobber-old-sections","--set-rpath",path,file] w = (do
      try
        let (d,_) ← readFileMode file
        if d then debugLine (s!"writing {file}").toUTF8
        writeOutput file r.out
        return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) w := by
  obtain ⟨ns,source,legacy,run⟩ := r.pathRows
  have ac (d : Bool) : change src (fileCommand (some file) false none false {} d path.toUTF8) = pure r.out := by
    have edit : RetainedPath.first src path.toByteArray = .ok r.out := r.wrote
    have nonempty : path.toByteArray.isEmpty = false := r.nonempty
    unfold selected at legacy run
    cases d <;> simp [-List.getLast?_filterMap,change,fileCommand,r.head,source,legacy,run,nonempty,edit,IO.ofExcept,
      show ByteArray.empty.isEmpty = true from rfl]
  rw [singleMode _ rfl file false false none {} (args file path plain literal)]
  simp only [catchIO,bindIO]
  cases hp : readFileMode file w with
  | error => rfl
  | ok v t =>
    obtain ⟨d,b⟩ := v
    have := read d b t hp
    subst b
    simp only [ac,pureIO]
    simp [r.changed,bne]
end Kept
