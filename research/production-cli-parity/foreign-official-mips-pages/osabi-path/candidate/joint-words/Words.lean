import Patchelf.CLI.Flags

open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI

namespace OsAbiWords

theorem emit_append (src : ByteArray) (x y : StoredNeeded.Words) :
    StoredNeeded.emit src (x ++ y) = StoredNeeded.emit (StoredNeeded.emit src y) x := by
  simp [StoredNeeded.emit, List.foldr_append]

def probe (src : ByteArray) (code : UInt8) (txt : ByteArray) (force : Bool) (output : System.FilePath) : IO Unit := do
  let v ← IO.ofExcept (view src)
  let tag := if force then 15 else 29
  let cell : Span := ⟨7,1⟩
  let header : StoredNeeded.Words := [(cell,⟨#[code]⟩)]
  let staged := src.set! 7 code
  let va ← IO.ofExcept (view staged)
  let (ws,reads) ← IO.ofExcept (mipsModePlan v src txt tag)
  let nextPlan := mipsModePlan va staged txt tag
  let same := nextPlan.toOption == some (ws,reads)
  let why := match nextPlan with | .ok _ => "ok" | .error msg => msg
  let raw := StoredNeeded.emit src (ws ++ header)
  let divided := reads.flatMap fun r => if r == v.ehdr then outsideFields r [cell] else [r]
  let h := setClassOsAbi v src code
  let standard := DynamicRows.write src (ws ++ header) reads
  let weakened := DynamicRows.write src (ws ++ header) divided
  let sequential := setClassPath staged txt force none 4096 false
  let objects := do return (← mipsPathObjects src) == (← mipsPathObjects raw)
  unless StoredNeeded.emit src header == staged do throw (IO.userError "header placement differs")
  IO.FS.writeBinFile output raw
  let flags := [linuxMips32 src,linuxMips32 staged,h.toOption == some staged,same,standard.toOption == some raw,
    weakened.toOption == some raw,sequential.toOption == some raw,objects.toOption == some true]
  IO.println (String.intercalate " " ((flags.map fun f => if f then "1" else "0") ++ [toString ws.length]) ++ "\t" ++ why)

end OsAbiWords

def main (args : List String) : IO Unit := do
  for line in (← IO.FS.readFile args.head!).trimAscii.toString.splitOn "\n" do
    let [path,code,force,out,txt] := line.splitOn "\t" | throw (IO.userError "bad case")
    OsAbiWords.probe (← IO.FS.readBinFile path) code.toNat!.toUInt8 txt.toUTF8 (force == "1") out
