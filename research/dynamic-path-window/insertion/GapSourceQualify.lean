import GapInsertionSuccess
import InsertionContext
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument GapInsertion
namespace ElfDenotation.GapInsertion
instance (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text)
    (rx rw relro dyn : NameOnly.RuntimeCore.Program) (ri wi li di sym got sectionSym poolSectionSym : Nat) :
    Decidable (SourceConditions source before mode path rx rw relro dyn ri wi li di sym got sectionSym poolSectionSym) :=
  by rw [sourceConditions_iff]; infer_instance
end ElfDenotation.GapInsertion

open ElfDenotation.GapInsertion NameOnly.RuntimeCore

def inspectSource (source : Buffer) (mode : RequestedEffects.PathMode) (path : Text)
    (compareOutput : Bool) : Except String String := do
  let before ← DirectBoundary.readBoundary source
  let [(rx,ri)] := before.image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 5)
    | throw "unique RX source role"
  let [(rw,wi)] := before.image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6)
    | throw "unique RW source role"
  let [(relro,li)] := before.image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 0x6474e552)
    | throw "unique RELRO source role"
  let [(dyn,di)] := before.image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 2)
    | throw "unique DYNAMIC source role"
  let (sym,got,sectionSym) ← PathWindowEdit.qualifiedSites source before
  let poolSectionSym ← PathWindowEdit.poolSectionSite source before
  let qualified := decide (SourceConditions source before mode path rx rw relro dyn ri wi li di sym got sectionSym poolSectionSym)
  unless compareOutput do return s!"sourceConditions={qualified}"
  let ds := requestedDynamicSize before mode path
  let fields := patches before.image rx rw relro ri wi li di sym got sectionSym poolSectionSym
    (rx.offset.val+rx.fileSize.val) (rx.address.val+rx.fileSize.val) (requestedPoolSize before mode path)
    (rw.offset.val-ds) (rw.address.val-ds) ds
  let watch ← InsertionContext.watch source before
  let extent ← mapExtent source before.image.programs watch.address watch.size
  let accepted := scalarCompatible source before.image.order fields extent.offset extent.size
  let target ← construct source before mode path
  let same := (List.range extent.size).all (fun i => target.byte (extent.offset+i) == source.byte (extent.offset+i))
  let code ← InsertionViews.code source before.image
  let codeChecks ← code.mapM fun range => do
    let mapped ← mapExtent source before.image.programs range.address range.bytes.size
    pure (scalarCompatible source before.image.order fields mapped.offset mapped.size,
      (List.range mapped.size).all fun i => target.byte (mapped.offset+i) == source.byte (mapped.offset+i))
  let codeCompatible := codeChecks.all Prod.fst
  let codeSame := codeChecks.all Prod.snd
  let equal := (List.range extent.size).find? fun i =>
    fields.any (fun pair => pair.1 ≤ extent.offset+i && extent.offset+i < pair.1+8) &&
      scalarCompatible source before.image.order fields (extent.offset+i) 1
  let equalResult ← match equal with
    | none => pure "none"
    | some i => do
      let sub ← mapExtent source before.image.programs (watch.address+i) 1
      require (sub.offset == extent.offset+i) "subextent changed mapping"
      let check := scalarCompatible source before.image.order fields sub.offset sub.size
      pure s!"offset:{sub.offset},accepted:{check},same:{target.byte sub.offset == source.byte sub.offset}"
  return s!"sourceConditions={qualified} rawSuccess=true watchVA={watch.address} watchOffset={extent.offset} watchSize={extent.size} scalarCompatible={accepted} emittedSame={same} codeCompatible={codeCompatible} codeSame={codeSame} equalOverlap={equalResult}"

def main (args : List String) : IO Unit := do
  let (compareOutput,args) := match args with
    | "--compare-output" :: rest => (true,rest)
    | rest => (false,rest)
  let [input,action,value] := args | throw (IO.userError "[--compare-output] INPUT rpath|runpath TEXT")
  let bytes := value.toUTF8.data.toList
  if noNul : ∀ b ∈ bytes, b ≠ 0 then
    let path : Text := ⟨bytes,noNul⟩
    let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
    let mode : RequestedEffects.PathMode ← match action with
      | "rpath" => pure .rpath
      | "runpath" => pure .runpath
      | _ => throw (IO.userError "expected rpath or runpath")
    match inspectSource source mode path compareOutput with
    | .ok result => IO.println result
    | .error error => throw (IO.userError error)
  else throw (IO.userError "NUL")
