import GNURoleQuery
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SelectedHash

def main (args : List String) : IO Unit := do
  let src := Buffer.ofByteArray (← IO.FS.readBinFile args[0]!)
  let image ← IO.ofExcept (SharedDocument.decode src)
  let obs ← IO.ofExcept (SelectedHash.read src image)
  let some payload := obs.gnu | throw (IO.userError "GNU absent")
  match GNURoleQuery.observe obs (GNURoleQuery.roles image) with
  | .error e => IO.println s!"named refusal={e}"
  | .ok view => IO.println s!"named accepted;empty={view.val.empty};symbols={view.val.symbols.length}"
  let table := gnuTable obs.symbols.length payload
  let ns := names obs.symbols
  IO.println s!"count={table.count};first={table.first};buckets={table.buckets};bloomWords={table.bloomWords};shift={table.shift}"
  IO.println s!"bloom={repr payload.bloom};buckets={repr payload.buckets};chains={repr payload.chains}"
  IO.println s!"dimensions={decide (0<table.first ∧ 0<table.buckets ∧ 0<table.bloomWords)};ordered={decide (SymbolHash.GNUOrdered table.count table.first table.buckets ns)};valid={decide (SymbolHash.SourceGNUValid table ns)}"
  IO.println s!"bloomFails={repr ((List.range table.count).filter fun i => table.first≤i && !table.bloomAccepts (SymbolHash.gnuHash (ns i)))}"
  for b in List.range table.buckets do
    let nodes := SymbolHash.gnuNodes table.count table.first table.buckets ns b
    IO.println s!"bucket={b};actual={table.bucket b};expected={nodes.headD 0};nodes={repr nodes};block={decide (SymbolHash.sourceGNUBlock table ns b)}"
  for text in ["first_provider","second_provider","__libc_start_main",""] do
    let q := text.toUTF8.data.toList
    IO.println s!"query={text};raw={repr (gnuQuery obs (fun _ _ _ => true) q)};checked={repr (checkedGNU obs (fun _ _ _ => true) q)}"
