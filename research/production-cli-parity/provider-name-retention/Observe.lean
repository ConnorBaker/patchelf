import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement
def test (a b : ByteArray) (p : List Names) (tags : Nat → Bool) : Except String Bool := do
  let original ← (← view a).stringRoles a tags
  let current ← (← view b).stringRoles b tags
  return current == original.map (Array.map fun (k,n) => (k,if k == 1 then rename p n else n))
def mark : Except String Bool → String
  | .ok true => "yes"
  | .ok false => "no"
  | .error e => "unavailable "++e
def main (args : List String) : IO Unit := do
  let [manifest] := args | throw (IO.userError "manifest required")
  for line in (← IO.FS.readFile manifest).trimAscii.toString.splitOn "\n" do
    let ws := line.splitOn "\t"
    let src ← IO.FS.readBinFile ws.getLast!
    let dst := ws[ws.length-2]!
    unless ← System.FilePath.pathExists dst do continue
    let out ← IO.FS.readBinFile dst
    if out == "SENTINEL".toUTF8 then continue
    let i := ws.idxOf "--replace-needed"
    let p := [(ws[i+1]!.toUTF8,ws[i+2]!.toUTF8)]
    let elected := do checkElected (← elect src) out p; pure true
    IO.println (String.intercalate "\t" [ws.head!, mark (test src out p pathStringTag),
      mark (test src out p stringRefTag), mark elected])
