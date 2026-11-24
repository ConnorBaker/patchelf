import Recorded
import Compound
open Editor Dynamic Header CommandLaw
open private cmd parsed from NixFixup
open private change afterInterpreterPrint from Main
namespace NixFixup
structure Kept (src : ByteArray) (eligible : ByteArray → Bool) where
  names : Names
  old : ByteArray
  header : check src = .ok ()
  original : pathNames? src = .ok (some names)
  path : Wheel.selected names 29 = [old]
  noLegacy : Wheel.selected names 15 = []
  chosen : SearchPath.shrink (m := Id) eligible old (Wheel.selected names 1) [] = old

def kept (src : ByteArray) (eligible : ByteArray → Bool) : Option (Kept src eligible) := do
  let ⟨(),head⟩ ← (witness (check src)).toOption
  let ⟨some ns,yes⟩ ← (witness (pathNames? src)).toOption | none
  let [old] := Wheel.selected ns 29 | none
  let target : ByteArray := SearchPath.shrink (m := Id) eligible old (Wheel.selected ns 1) []
  let ⟨r,l,t⟩ ← FileReading.verified (Wheel.selected ns 29 = [old] ∧ Wheel.selected ns 15 = [] ∧
    target = old)
  return ⟨ns,old,head,yes,r,l,t⟩

theorem Kept.file (p : Kept src eligible) (file : String) (plain : file.startsWith "-" = false)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env) (read : IO.FS.readBinFile file env = .ok src wr)
    (opens : Recorded.Opened src (Recorded.answer eligible p.old (Wheel.selected p.names 1) []).2 wr next) :
    mainBytes (["--shrink-rpath",file].map String.toUTF8) w = .ok 0 next := by
  have run := Recorded.selected src p.old eligible (Wheel.selected p.names 1) [] opens
  rw [p.chosen] at run
  obtain ⟨ns,old,head,names,single,legacy,_⟩ := p
  dsimp [Wheel.selected] at single legacy run
  have stage : change src (cmd (some file)) wr = .ok src next := by
    simp [-List.getLast?_filterMap,-beq_iff_eq,change,cmd,fileCommand,afterInterpreterPrint,head,names,
      single,legacy,-bind_pure_comp,bindIO,pureIO,run,IO.ofExcept,show ByteArray.empty.isEmpty = true from rfl]
  rw [mainBytes_text,singleCommand _ rfl file false false none {} false none none (parsed file plain)]
  change change src (fileCommand (some file) false none false {} false false none none [] (shrinking := true)) wr = .ok src next at stage
  simp [fileErrors,fileAction,catchIO,bindIO,readFileMode_quiet quiet read,stage,pureIO,bne,-bind_pure_comp]
end NixFixup
