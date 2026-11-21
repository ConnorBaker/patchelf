import SelectedEq
import OriginalDomain
import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView Fields
open Patchelf.Research.Growth Patchelf.Research.FieldFusion
private def attached (x : Except String α) : Except String {v // x=.ok v} :=
  match x with | .ok v => .ok ⟨v,rfl⟩ | .error e => .error e
#print axioms selected_eq
def main (argv : List String) : IO Unit := do
  let [input,request,destination] := argv | throw (IO.userError "source request output")
  let original ← IO.FS.readBinFile input
  let v ← IO.ofExcept (view original)
  let b ← IO.ofExcept (mipsPathSource v original false)
  let o ← IO.ofExcept (elect b)
  let refs ← IO.ofExcept (o.v.dynamicStrings b)
  let text := request.toUTF8
  let ⟨h⟩ ← IO.ofExcept (qualify o b text refs 4096)
  have same := selected_eq o b text refs 4096 h
  let ⟨out,run⟩ ← IO.ofExcept (attached (insertDynamicString b text 15 false none 4096 false true none false false true))
  have _oldRun : SelectedReference.insertDynamicString b text 15 false none 4096 false true none false false true=.ok out := same.trans run
  let old ← IO.ofExcept (SelectedReference.insertDynamicString b text 15 false none 4096 false true none false false true)
  unless old==out do throw (IO.userError "old/new whole bytes differ")
  IO.FS.writeBinFile destination out
  IO.println (b.size,out.size,"source qualified; selected source-bound body = recorded actual body")
