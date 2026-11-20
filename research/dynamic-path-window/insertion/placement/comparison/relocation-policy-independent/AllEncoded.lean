import RelocationNames
open ElfDenotation Growth LocalRoles RuntimeSymbolBindings RelocationNames TypedRelocations
/-- The shared step instantiated with allEncoded is the original map over every row. -/
theorem readDemands_all (src : Buffer) (input : Input) (sym : Symbols) (rows : List (Row .rela)) :
    @readDemands allEncoded src input sym rows =
      rows.mapM (fun (r : Row .rela) => readDemand src input sym r.rawSymbol.toNat) := by
  change (do
    require (rows.all (fun _ => true)) "unsupported AArch64 relocation type in symbol-query profile"
    (rows.filter (fun _ => true)).mapM (fun (r : Row .rela) => readDemand src input sym r.rawSymbol.toNat)) = _
  simp [require,Bind.bind,Except.bind,Pure.pure,Except.pure]
