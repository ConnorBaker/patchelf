import Patchelf.Elf.Parser
import Patchelf.Elf.GrowEOF
open Patchelf.Elf

def projection (e : ElfFile) : List Nat :=
  [e.phdrs.size,e.header.phoff.val,e.header.shoff.val,(e.phdrs.back?.map (·.flags.toNat)).getD 0,
    (e.dynstrIdx.bind (fun i => e.sections[i]?) |>.map (·.offset.val)).getD 0]

def main (args : List String) : IO Unit := do
  let .ok p := parse (← IO.FS.readBinFile args.head!) | throw (IO.userError "parse")
  let e := p.elf
  let noneSelected := Array.replicate e.sections.size false
  let reads := e.sections.mapIdx (fun i _ => e.dynstrIdx == some i)
  let writes := e.sections.map (fun s => s.flags &&& 1 != 0)
  let cases := [("source",e),("default",growEOFWith none e),
    ("empty",growEOFWith none e (some noneSelected)),("dynstr",growEOFWith none e (some reads)),
    ("writable",growEOFWith none e (some writes)),("shared",growEOFWith none e (some reads) true),
    ("earlier-default-body",growEOFWithFreshPtLoadReloc none e true)]
  for (k,out) in cases do IO.println (k ++ " " ++ reprStr (projection out))
  unless projection e == projection (growEOFWith none e) do throw (IO.userError "default not stationary")
  let ro := growEOFWith none e (some reads) true
  let rw := growEOFWith none e (some writes) true
  unless ro.phdrs.size == e.phdrs.size+1 && (ro.phdrs.back?.map (·.flags)) == some 4 &&
      (rw.phdrs.back?.map (·.flags)) == some 6 do throw (IO.userError "no authority discriminator")
