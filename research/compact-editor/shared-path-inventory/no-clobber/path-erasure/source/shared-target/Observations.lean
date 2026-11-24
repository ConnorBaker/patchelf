import Editor.Dynamic
import Editor.SymbolVersion
import Editor.SymbolRename
import Editor.ResolutionNote
open Editor
private def agrees [BEq α] (reader : ByteArray → Except String α) (a b : ByteArray) : Bool :=
  match reader a, reader b with
  | .ok x, .ok y => x == y
  | _, _ => false

def main (argv : List String) : IO Unit := do
  let [p,q,r] := argv | throw (IO.userError "expected original, separate named pool and renamed directory")
  let a ← IO.FS.readBinFile p
  let b ← IO.FS.readBinFile q
  let renamed ← IO.FS.readBinFile r
  let pool ← IO.ofExcept (Section.namedEntry a ".dynstr".toUTF8)
  let tests := [("mapped names", agrees Dynamic.observe a b), ("mapped entry values", agrees Dynamic.entryValues a b),
    ("named numeric prefix", agrees Dynamic.prefixWords a b), ("named path print",agrees Dynamic.printPath? a b),
    ("symbol versions",agrees SymbolVersion.read a b),
    ("cache observation",agrees ResolutionNote.inspect a b),("fixed original string pool",pool.file.bytes a == pool.file.bytes b)]
  for (label,ok) in tests do IO.println s!"{label} {ok}"
  let source := (Dynamic.pathNames? a).toOption.any (·.isSome)
  let divergent := match Dynamic.pathNames? b with | .error msg => msg == "named path owners differ" | _ => false
  IO.println s!"unified source succeeds {source}, split result fails the tagged owner {divergent}"
  let symbol := agrees SymbolRename.read a renamed
  let lostPath := (Dynamic.printPath? renamed).toOption.isNone && (Dynamic.pathNames? renamed).toOption.isNone
  IO.println s!"renamed .dynamic preserves full symbol reading {symbol}, loses named path readers {lostPath}"
  let splitSymbols := match SymbolRename.read b with | .error err => err == "named and runtime string tables differ" | _ => false
  IO.println s!"separate named .dynstr fails symbol ownership {splitSymbols}"
  unless tests.all (·.2) && source && divergent && symbol && lostPath && splitSymbols do throw (IO.userError "different observer premise")
