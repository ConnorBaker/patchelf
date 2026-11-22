import EntryObservation
open Patchelf Elf CLI ClassView MappedPathSet

def main (args : List String) : IO UInt32 := do
  let [file, dest, wanted, address, owner, variant, context] := args
    | throw (IO.userError "source dest spelling address class|stored variant context")
  let src ← IO.FS.readBinFile file
  let va := address.toNat!
  let operand := fun (bytes : ByteArray) => do
    let v ← view bytes
    let (ls,_) ← InitialLoadTail.activation v bytes .glibcOpened
    v.runtimeBytes (some ls) bytes va 1
  let byte := FileConsumer.retain "opened byte" operand
  let hash := "sdfjjsa4m5m5pddbg7qqd7zymszfpnm3".toUTF8
  let edge : FileConsumer := ⟨"drop libseccomp reference", fun _ out => do
    for i in [:out.size] do
      if out[i]? == hash[0]? && out.extract i (i+hash.size) == hash then throw "retained libseccomp reference"⟩
  let consumers := match context with
    | "both" => [byte,edge] | "byte" => [byte]
    | "entry" => [FileConsumer.retain "entry exit" EntryObservation.exitBit] | _ => []
  let raw := wanted.toUTF8
  let argv := ["--set-rpath",wanted,"--output",dest,file]
  if variant == "normal" then return ← runFlags argv false fun _ => consumers
  let a : FlagArgs := {values := [("--set-rpath",.inr raw),("--output",.inl dest)],files := #[file]}
  let o : Options := {outputPath := some dest,consumers}
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing original path roles")
  let placed ← IO.ofExcept (if owner == "class" then setClassPath src raw false none 4096 false else stored src s 29 raw)
  let prepareOne := fun out => do
    let _ ← checkedCandidate src s raw false out
    let ready ← pathOrNeededBytes a o src out
    need (ready.1 == out) "preparation changed candidate"
    checkFileContext o src ready.1
    return ready
  let ready ← IO.ofExcept (match variant with
    | "bare" => prepareOne placed
    | "full" => cleanup src s placed >>= prepareOne
    | "pair" => match cleanup src s placed >>= prepareOne with
      | .ok x => .ok x
      | .error first => (prepareOne placed).orElseLazy fun _ => .error first
    | "one" => do
      let (ls,_) ← InitialLoadTail.activation s.view src .glibcOpened
      let site ← s.view.runtimeOrigin (some ls) src va 1
      cleanup src s placed [site] >>= prepareOne
    | _ => .error "unknown comparison")
  commitPrepared a o file src ready
  return 0
