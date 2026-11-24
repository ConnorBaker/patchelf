import OneInput

open Editor CommandLaw
open private Command Command.mk change options argument debugLine from Main
namespace Qualified

def runpath (names : Dynamic.Names) (tag : Nat) :=
  names.filterMap fun x => if x.1 == tag then some x.2 else none

def request (file : String) (path : ByteArray) (debug : Bool) : Command :=
  Command.mk true #[file] none none none debug false .empty false none false none false none false false
    {} false false false [] [] {} false false false (some path) none []

/-- A single original RUNPATH literally equal to the request needs no edit, allocation or owner revalidation. -/
theorem identical (file : String) (src path : ByteArray) (ns : Dynamic.Names) (debug : Bool)
    (head : Header.check src = .ok ()) (reads : Dynamic.pathNames? src = .ok (some ns))
    (legacy : runpath ns 15 = []) (active : runpath ns 29 = [path]) :
    change src (request file path debug) = pure src := by
  simp only [runpath,beq_iff_eq] at legacy active
  cases debug <;>
    simp [-List.getLast?_filterMap,change,request,head,reads,legacy,active,
      IO.ofExcept,show ByteArray.empty.isEmpty = true from rfl]
private theorem argv (file path : String) (plain : file.startsWith "-" = false)
    (literal : path.startsWith "@" = false) :
    options start ["--no-clobber-old-sections","--set-rpath",path,file] =
      pure (some (request file path.toUTF8 false)) := by
  unfold start fileCommand request
  rw [options,options]
  simp only [argument,literal,Bool.false_eq_true,ite_false,pure_bind]
  rw [options]
  · simp [options,Option.toArray,plain]
  all_goals intros; subst file; revert plain; decide +kernel

theorem identicalFile (file path : String) (plain : file.startsWith "-" = false)
    (literal : path.startsWith "@" = false) (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : IO.FS.readBinFile file env = .ok src wr)
    (head : Header.check src = .ok ()) (ns : Dynamic.Names) (reads : Dynamic.pathNames? src = .ok (some ns))
    (legacy : runpath ns 15 = []) (active : runpath ns 29 = [path.toUTF8]) :
    main ["--no-clobber-old-sections","--set-rpath",path,file] w = .ok 0 wr := by
  have opts := argv file path plain literal
  simp only [start,fileCommand,Option.toArray] at opts
  have kept : change src (request file path.toByteArray false) = pure src := identical file src path.toUTF8 ns false head reads legacy active
  have normal : main ["--no-clobber-old-sections","--set-rpath",path,file] = (do
      try
        let (d,b) ← readFileMode file
        let out ← change b (request file path.toUTF8 d)
        if out != b then
          if d then debugLine (s!"writing {file}").toUTF8
          writeOutput file out
        return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1) := by
    unfold request at opts
    simp [main,opts,readFileMode,request,← Array.forIn_toList,List.forIn_cons,bind_assoc]
    iterate 3 congr 1
    funext level
    cases level <;> simp [← bind_pure_comp]
    all_goals repeat' (congr 1; funext x)
    all_goals split <;> simp_all
    all_goals split <;> simp_all
  rw [normal]
  simp [catchIO,bindIO,readFileMode_quiet quiet read,kept,pureIO]
  rfl
end Qualified
