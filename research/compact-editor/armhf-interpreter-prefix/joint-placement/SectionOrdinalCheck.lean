import RoleRead
import ElfPairExtent
open Editor.Header ElfTheory

def main (args : List String) : IO Unit := do
  let [phase] := args | throw (IO.userError "expected emit or observe")
  let interp := "/lib/ld-linux-aarch64.so.1".toUTF8
  let path := "/foo:/bar:/xxxxxxxxxxxxxxx".toUTF8
  for lane in ["low", "high"] do
    let src ← IO.FS.readBinFile (lane ++ ".src")
    let some o := Removal.original? src true | throw (IO.userError "source directory")
    let some b := ElfPairExtent.build? src path interp | throw (IO.userError "source refused")
    if phase == "emit" then IO.FS.writeBinFile (lane ++ ".pair") (emit src b.writes)
    else
      for label in ["pair", "split", "permuted", "permuted.next"] do
        let out ← IO.FS.readBinFile (lane ++ "." ++ label)
        let some f := Removal.original? out true | throw (IO.userError "output directory")
        let next := label == "permuted.next"
        unless PathRole.interpreters out f.root.programs == (some interp, some interp, some interp) &&
            Removal.roleNames 29 f.tables f.rows == some [[path], [path], [path]] &&
            (o.lines == f.lines) == !next &&
            (Editor.ResolutionNote.state src == Editor.ResolutionNote.state out) == (label != "pair") &&
            (next || b.held.all (fun a => a.bytes src == a.bytes out)) do throw (IO.userError label)
