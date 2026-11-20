import Lean.Data.PrefixTree

open Lean

private def paths : PrefixTree UInt8 Nat compare :=
  (PrefixTree.empty.insert [0xff] 1).insert [0xff, 2, 3] 3

def main : IO Unit := do
  let cases : List (List UInt8) := [[0xff], [0xff, 2], [0xff, 2, 3], [0xff, 2, 4]]
  for q in cases do
    let expected := ([([0xff, 2, 3], 3), ([0xff], 1)] : List (List UInt8 × Nat)).findSome?
      fun (k, v) => if k.isPrefixOf q then some v else none
    IO.println s!"{q}: lookup={repr (paths.findLongestPrefix? q)}, declared={repr expected}"
