import GroupedConstruction
import ListPairs
open Patchelf Elf ClassView CLI StoredNeeded I386Process I386Construction
private def roleSet (tag : Nat) (text : ByteArray) (old fresh : List Refs) :=
  old.isEqv fresh fun a b => retained b == retained a && paths b == wanted a tag text

/-- Counterpart output classifier, used only on independently obtained files. -/
private def classify (src out raw : ByteArray) : Except String (PLift (PackageSet src out raw false 3)) := do
  let ⟨old,hr⟩ ← I386Image.getRead (do (← view src).stringRoles src pathStringTag)
  let ⟨fresh,hf⟩ ← I386Image.getRead (do (← view out).stringRoles out pathStringTag)
  let ⟨abi,rows⟩ ← I386Image.demand (out[7]?=some 3 ∧ roleSet 29 raw old fresh=true) "package request differs"
  have pairs := (isEqv_pairs _ _ _).mp rows
  letI : LawfulBEq ByteArray := byteArrayLawfulBEq
  return ⟨⟨abi,old,fresh,hr,hf,pairs.1,by
    intro pair mem
    simpa using pairs.2 pair mem⟩⟩

private def check (src out : ByteArray) (raw : ByteArray) :
    Except String (List Bool × List (List Nat) × List Bool) := do
  let before ← view src
  let after ← view out
  let old ← before.stringRoles src pathStringTag
  let fresh ← after.stringRoles out pathStringTag
  let outcomes := (old.zip fresh).map fun (a,b) =>
    retained b == retained a && paths b == wanted a 29 raw
  let sameReads := fun {α : Type} [BEq α] (r : ByteArray → Except String α) =>
    match r src,r out with | .ok a,.ok b => a==b | _,_ => false
  let free := fun (b:ByteArray) => ((noRuntimeCache b.size).run b).isOk
  let segments := before.segments.toList.zipIdx.all fun (s,i) =>
    !I386Image.finishKind s || (after.segments[i]?.any fun t => t.file.bytes out == s.file.bytes src)
  let extra := [sameReads i386Imports,sameReads i386PathObjects,sameReads osPathPayloads,
    free src && free out,(retainRuntimeRelocations src out).isOk,segments]
  unless !roleSet 29 raw old fresh.dropLast && old.length==fresh.length && out[7]?==some 3 do throw "role length or OSABI"
  return (outcomes, fresh.map (fun a => a.toList.map Prod.fst),extra)

private def run : IO Unit := do
  let some root ← IO.getEnv "I386_PACKAGE_CASES" | throw (IO.userError "missing case directory")
  let w := System.FilePath.mk root
  let src ← IO.FS.readBinFile (w/"source.elf")
  let text := "$ORIGIN/libs"
  let actual ← IO.ofExcept (mainCommand src text true false)
  let dest := (w/"actual-main.elf").toString
  let rc ← _root_.main (GroupDispatch.command false text "Linux" dest (w/"source.elf").toString false)
  unless rc==0 && (← IO.FS.readBinFile dest)==actual.val do throw (IO.userError "normal Main bytes")
  for (file,expected) in [("actual-main.elf",[true,true,true]),("upstream.elf",[true,true,true]),
      ("different-mode.elf",[false,false,false])] do
    let out ← IO.FS.readBinFile (w/file)
    let (agrees,tags,extra) ← IO.ofExcept (check src out text.toUTF8)
    unless (classify src out text.toUTF8).isOk == expected.all id && agrees==expected && (actual.val==out)==(file=="actual-main.elf") do
      throw (IO.userError s!"unexpected result {file}")
    IO.println (file,agrees,tags,extra)
#eval run
