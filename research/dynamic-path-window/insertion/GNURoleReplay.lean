import GNURoleQuery
import Lean
open ElfDenotation Growth Growth.FormatSpec LocalRoles SelectedHash GNURoleQuery

def capture (path : String) : IO (Except String (SharedDocument.Image × Observation)) := do
  let source := Buffer.ofByteArray (← IO.FS.readBinFile path)
  return do
    let image ← SharedDocument.decode source
    let observed ← SelectedHash.read source image
    return (image,observed)

def gnuValid (obs : Observation) : Bool :=
  match obs.gnu with
  | none => false
  | some payload => decide (SymbolHash.SourceGNUValid
      (gnuTable obs.symbols.length payload) (names obs.symbols))

def rawKeys (obs : Observation) := obs.symbols.map fun m =>
  (m.1,(List.finRange 20).map m.2)

def main (files : List String) : IO Unit := do
  let sourcePath :: targets := files | throw (IO.userError "source and target paths required")
  let .ok (source,old) ← capture sourcePath | throw (IO.userError "source decode failed")
  for path in targets do
    match ← capture path with
    | .error error => IO.println (Lean.Json.mkObj [("file",Lean.toJson path),("error",Lean.toJson error)]).compress
    | .ok (target,fresh) =>
      let oldRoles := roles source
      let newRoles := roles target
      let normalized := old.symbols.map (meaning oldRoles old.order) ==
        fresh.symbols.map (meaning newRoles fresh.order)
      let check := (comparison old fresh oldRoles newRoles).toOption.isSome
      let queries := (((List.range old.symbols.length).map (names old.symbols)).eraseDups ++
        [[],[255],[47,110,111,45,115,117,99,104,45,115,121,109,98,111,108]])
      let eligibleAll : Nat → RoleMeaning → Bool := fun _ _ => true
      let replay := queries.all fun q => decide
        (checkedGNU old (context oldRoles eligibleAll) q =
         checkedGNU fresh (context newRoles eligibleAll) q)
      let invalidRoles := (comparison old fresh oldRoles (fun i => 999 :: newRoles i)).toOption.isSome
      let rawContext : Context := fun order _ symbol => sectionIndex order symbol == 11
      let rawDistinction := queries.any fun q => decide
        (gnuQuery old rawContext q ≠ gnuQuery fresh rawContext q)
      IO.println (Lean.Json.mkObj [("file",Lean.toJson path),
        ("oldCount",Lean.toJson old.symbols.length),("newCount",Lean.toJson fresh.symbols.length),
        ("oldGNUValid",Lean.toJson (gnuValid old)),("newGNUValid",Lean.toJson (gnuValid fresh)),
        ("rawSymbolEquality",Lean.toJson (rawKeys old == rawKeys fresh)),
        ("roleSymbolEquality",Lean.toJson normalized),("allQueryCertificate",Lean.toJson check),
        ("negativeRoleMapRejected",Lean.toJson (!invalidRoles)),
        ("rawOrdinalContextDistinguishes",Lean.toJson rawDistinction),("queryReplay",Lean.toJson replay),("sampleQueries",Lean.toJson queries.length),
        ("oldSectionIndices",Lean.toJson (old.symbols.map (sectionIndex old.order))),
        ("newSectionIndices",Lean.toJson (fresh.symbols.map (sectionIndex fresh.order)))]).compress
