import Editor.SymbolRename

/-- Compare the exported symbol, empty GNU index and earlier duplicate section on actual ELF inputs. -/
def main (args : List String) : IO Unit := do
  let [full, empty, alias] := args | throw (IO.userError "expected three files")
  let read := fun (p : String) => do return Editor.SymbolRename.read (← IO.FS.readBinFile p)
  let x ← IO.ofExcept (← read full)
  let y ← IO.ofExcept (← read empty)
  IO.println s!"same reading {decide (x = y)}, accepts earlier named owner {(← read alias).isOk}"
