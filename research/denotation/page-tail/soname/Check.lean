import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.CLI
open Patchelf.Elf.ClassView Patchelf.Elf.ClassView.MappedPathSet

def sample (src : ByteArray) (mode : ProgramTableUse) : Except String UInt8 := do
  let some s ← pathNameSourceFor mode src | throw "requires registered source"
  let (_,worlds) ← initialObjectsAt src s
  let some (_,roles) := worlds.find? (fun w => w.1==4096) | throw "no 4K world"
  let [(_,[(0,2,none,1,data)])] := roles | throw "missing unique sampled object"
  return (data[0]?.bind (·[0]?)).getD 0

def main (args : List String) : IO Unit := do
  let [original,name,issued] := args | throw (IO.userError "need original, name, issued")
  let a : FlagArgs := {values := [("--set-soname",.inl name),("--output",.inl issued)],files := #[original]}
  let opts : Options := {outputPath := some ⟨issued⟩}
  let src ← IO.FS.readBinFile original
  let dst ← IO.FS.readBinFile issued
  let parsed ← ordinaryPathInput a src
  let out ← ordinaryPathBody a opts src false parsed
  let (ready,_) ← IO.ofExcept (pathBytes a opts src out)
  let (candidate,_) ← IO.ofExcept (pathBytes a opts src dst)
  let old ← IO.ofExcept (initialObjects src)
  let fresh ← IO.ofExcept (initialObjects dst)
  IO.println s!"class={classFlags a} ordinary={out == dst} publication={ready == dst} proposed={candidate == dst}"
  IO.println s!"main={← IO.ofExcept (sample dst .linuxMain)} opened={← IO.ofExcept (sample dst .glibcOpened)}"
  match retainObjectValues src dst old fresh with
  | .ok () => IO.println "retained"
  | .error why => IO.println why
