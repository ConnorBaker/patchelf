import Shrink

open Editor CommandLaw NixFixup
namespace NixFixup
/-- One unavailable absolute prefix and one class/machine match. The later absolute
    candidate is not opened. The relative entry is retained for the runtime loader. -/
theorem twoOpens (src old dep missing chosen later relative : ByteArray)
    (dirs : SearchPath.components old true = [missing,chosen,later,relative])
    (a : missing[0]? = some 47) (b : chosen[0]? = some 47) (c : later[0]? = some 47)
    (d : relative[0]? ≠ some 47)
    (miss : SearchPath.provider src (missing.push 47 ++ dep) none wr = .ok false one)
    (hit : SearchPath.provider src (chosen.push 47 ++ dep) none one = .ok true next) :
    probe src old dep wr = .ok (chosen ++ ":".toUTF8 ++ relative) next := by
  simp [probe,SearchPath.shrink,dirs,List.forIn_cons,List.filterM,List.filterAuxM,
    a,b,c,d,-bind_pure_comp,bindIO,pureIO,miss,hit,List.intersperse]

/-- Only the two primitive provider outcomes remain filesystem inputs to publication. -/
def fromOriginal (src : ByteArray) : Except String {out // ∃ (text : String) (miss winner dep : ByteArray),
    Fit.Published src out text ∧ ∀ (file : String) w env wr one next, file.startsWith "-" = false →
    (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → IO.FS.readBinFile file env = .ok src wr →
    SearchPath.provider src (miss.push 47 ++ dep) none wr = .ok false one →
    SearchPath.provider src (winner.push 47 ++ dep) none one = .ok true next →
    mainBytes (["--shrink-rpath",file].map String.toUTF8) w = (do
      try writeOutput file out; return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) next} := do
  match originally : Dynamic.pathNames? src with
  | .ok (some [(1,dep),(29,old)]) =>
    match hparts : SearchPath.components old true with
    | [miss,winner,late,rel] =>
      let target := winner ++ ":".toUTF8 ++ rel
      let text := (String.fromUTF8? target).getD ""
      if shape : miss[0]? = some 47 ∧ winner[0]? = some 47 ∧ late[0]? = some 47 ∧ rel[0]? ≠ some 47 ∧ text.toUTF8 = target then
        let ⟨out,published,rest⟩ ← qualify src text
        return ⟨out,by
          obtain ⟨previous,lib,names,file⟩ := rest
          rw [originally] at names
          simp at names
          obtain ⟨rfl,rfl⟩ := names
          refine ⟨text,miss,winner,dep,published,?_⟩
          intro f w env wr one next plain quiet read no yes
          apply file f w env wr next plain quiet read
          have selected := twoOpens src old dep miss winner late rel hparts shape.1 shape.2.1 shape.2.2.1 shape.2.2.2.1 no yes
          rw [shape.2.2.2.2]; exact selected⟩
      else throw "requires a UTF-8 path with three absolute directories and a relative fallback"
    | _ => throw "requires four directories"
  | _ => throw "requires one NEEDED and RUNPATH"

end NixFixup
#print axioms NixFixup.fromOriginal
