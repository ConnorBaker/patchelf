import DynamicWitness
open Patchelf.Research.ProductionInsertion Patchelf.Research.SourceStage

private def witness (src : ByteArray) (s : String) (a : Input) :
    Except String (Σ i : SelectedInput src s a 29,
      {m : MaterialAdmission.Packet src s a // DynamicInput i.toTypedInput false m.old}) := do
  let i ← typedWitness src s a 29
  let m ← MaterialAdmission.qualify src s a
  match spare : a.v.format.checkSpare src a.dyn.file (a.ids src).size with
  | .error e => throw e
  | .ok () => return ⟨i,m,i.dynamic_of_spare m spare⟩

def main (args : List String) : IO Unit := do
  let s := "$ORIGIN/lib"
  if args.isEmpty then throw <| IO.userError "supply original ELF64 little-endian binaries"
  for file in args do
    let src ← IO.FS.readBinFile file
    let .ok a := readOrdinary src | throw <| IO.userError s!"{file}: source selection"
    let start ← IO.monoMsNow
    match witness src s a with
    | .error e => throw <| IO.userError s!"{file}: {e}"
    | .ok ⟨i,m⟩ => IO.println s!"{file} typed={i.pre.size} raw={m.val.old.size} witness_ms={(← IO.monoMsNow)-start}"
    match witness src s {a with strsz := a.strtab} with
    | .error e => IO.println s!"conflated DYNAMIC slots refused: {e}"
    | .ok _ => throw <| IO.userError "witness accepted distinct active coordinate slots as one"
