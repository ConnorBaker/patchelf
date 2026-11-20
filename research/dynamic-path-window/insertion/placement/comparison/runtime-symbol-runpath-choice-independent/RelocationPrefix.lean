import TypedRuntimeRoles
open ElfDenotation TypedRelocations RuntimeRoles
def main (args : List String) : IO Unit := do
  for file in args do
    let b := Growth.Buffer.ofByteArray (← IO.FS.readBinFile file)
    let view ← IO.ofExcept (capture b)
    let some plt := view.plt | throw (IO.userError "no DT_JMPREL")
    let some row := plt.rows.head? | throw (IO.userError "empty DT_JMPREL")
    IO.println s!"{file} raw-symbol={row.rawSymbol.toNat} relocation-type={row.typeCode.toNat}"
    let r := Replacement.SymbolRelocations.remapInfo (Equiv.refl (Fin 3)) ((row.rawSymbol.toUInt64 <<< 32) ||| row.typeCode.toUInt64)
    IO.println s!"elected-prefix-remap {repr r}"
