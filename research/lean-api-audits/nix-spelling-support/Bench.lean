import Projection
import Lean.Data.PrefixTree
open Patchelf.Elf Patchelf.Elf.ClassView MappedPathSet
namespace PoolReview
def greedy (tree : Lean.PrefixTreeNode UInt8 Nat compare) (input : List UInt8) : Option Nat :=
  match tree,input with
  | .Node value _, [] => value
  | .Node value children, b::bs =>
    (children.get? b >>= fun child => greedy child bs) <|> value
def trie (pool : ByteArray) (names : List ByteArray) : List Span := Id.run do
  let tree : Lean.PrefixTree UInt8 Nat compare :=
    names.foldl (fun t n => t.insert n.data.toList.reverse n.size) ∅
  let mut history : List UInt8 := []
  let mut spans := [Span.mk 0 1]
  for i in [:pool.size] do
    if pool[i]! == 0 then
      if let some len := greedy tree.val history then spans := ⟨i-len,len+1⟩::spans
    history := pool[i]! :: history
  return spans
def covers (spans : List Span) (i : Nat) := spans.any fun s => s.pos ≤ i && i < s.pos+s.len
def lit (bs : List UInt8) : ByteArray := ⟨bs.toArray⟩
def test : IO Unit := do
  let t : Lean.PrefixTree UInt8 Nat compare := (∅ : Lean.PrefixTree ..).insert [1] 1 |>.insert [1,2,3] 3
  IO.println s!"prefix stock={t.findLongestPrefix? [1,2,4]} exact={greedy t.val [1,2,4]}"
  let mut count := 0
  for pool in [[],[255,0],[1,255,0,255,0],[0,0],[1,2,0,3,0],[0,3],[1,2,3]] do
    for names in [[],[[]],[[255],[255]],[[],[255]],[[2,0,3]],[[1,2],[2]],[[3],[1,2,3]]] do
      let p := lit pool
      let ns := names.map lit
      let want := spellingReads p ns
      for f in [hashed,trie] do
        let got := f p ns
        unless (List.range (p.size+2)).all (fun i => covers want i == covers got i) do
          throw (IO.userError s!"different support on {pool} {names}")
      count := count+1
  IO.println s!"{count} source/name combinations passed both alternative footprints"
end PoolReview
open PoolReview
def main (args : List String) : IO Unit := do
  let [method,srcPath] := args | test
  let bytes ← IO.FS.readBinFile srcPath
  let some source ← IO.ofExcept (pathNameSource bytes) | throw (IO.userError "missing roles")
  let some role := source.linked[0]? | throw (IO.userError "missing linked role")
  let names := roleNames source role false
  let t ← IO.monoMsNow
  let spans : List Span := (if method == "hash" then hashed else trie) role.pool names
  let checksum := spans.foldl (fun n s => n+s.pos+s.len) 0
  let z ← IO.monoMsNow
  IO.println s!"{method} pool={role.pool.size} names={names.length} spans={spans.length} checksum={checksum} ms={z-t}"
