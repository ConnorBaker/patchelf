import Fixtures
import Public
open Editor CommandLaw Kept
open private debugLine from Main

namespace Kept
def requests : List (ByteArray × String) :=
  [Frozen.guest,Frozen.dso].flatMap fun src =>
    ["providers/../providers","$ORIGIN/providers"].map fun p => (src,p)

private theorem literals : requests.all (fun (_,p) => !p.startsWith "@") := by decide +kernel

private theorem computed : requests.all (fun (src,p) => (inspect src p.toUTF8).isSome) := by native_decide

theorem sources_publish {src : ByteArray} {path file : String} (member : (src,path) ∈ requests)
    (plain : file.startsWith "-" = false)
    (read : ∀ d b t, readFileMode file w = .ok (d,b) t → b = src) :
    ∃ out, RetainedPath.Meaning src out path.toUTF8 ∧
      main ["--no-clobber-old-sections","--set-rpath",path,file] w = (do
        try
          let (d,_) ← readFileMode file
          if d then debugLine (s!"writing {file}").toUTF8
          writeOutput file out
          return 0
        catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) w := by
  let r := (inspect src path.toUTF8).get (List.all_eq_true.mp computed (src,path) member)
  have literal : path.startsWith "@" = false := by
    simpa using (List.all_eq_true.mp literals (src,path) member)
  exact ⟨r.out,r.meaning,r.publish _ plain literal read⟩
end Kept
#print axioms Kept.sources_publish
