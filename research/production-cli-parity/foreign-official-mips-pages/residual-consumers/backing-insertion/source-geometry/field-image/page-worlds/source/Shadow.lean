import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView
private def origins (w : Nat × List LoadPages × List Nat) :=
 (w.1,w.2.2,(pageOrigin w.2.1 ⟨0x40021c,272⟩))
def main (argv : List String) : IO Unit := do
 let [file,expected] := argv | throw (IO.userError "fixture")
 let b ← IO.FS.readBinFile file
 let v ← IO.ofExcept (view b)
 let dyn ← IO.ofExcept (v.section b ".dynamic")
 let ws ← IO.ofExcept (phtWorlds v (fun i => v.format.field b v.format.program (v.phBase i)) .both)
 let backing ← IO.ofExcept (v.backing b dyn.addr dyn.file.len)
 IO.println ("nominal",backing.pos,backing.len,"worlds",ws.map origins)
 let nominal ← IO.ofExcept (v.format.rows b dyn.file)
 let some world := ws.head? | throw (IO.userError "no world")
 let (_,mapped) ← IO.ofExcept (v.mappedDynamic b world.2.1 4148)
 IO.println ("same nominal/mapped rows",nominal==mapped)
 unless (nominal==mapped)==(expected=="equal") do throw (IO.userError "semantic shadow distinction")
 IO.println ("actual source qualifier",(mipsPathSource v b true).isOk)
 unless backing.pos=540 && ws.length=1 && (ws.map origins)==[(4096,[4148,4148],some 4636)] &&
  !(mipsPathSource v b true).isOk do throw (IO.userError "shadow discrimination changed")
