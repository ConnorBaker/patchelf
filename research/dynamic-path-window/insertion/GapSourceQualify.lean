import GapInsertionSuccess
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument GapInsertion
namespace ElfDenotation.GapInsertion
instance (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text)
    (rx rw relro dyn : NameOnly.RuntimeCore.Program) (ri wi li di sym got sectionSym poolSectionSym : Nat) :
    Decidable (SourceConditions source before mode path rx rw relro dyn ri wi li di sym got sectionSym poolSectionSym) :=
  by rw [sourceConditions_iff]; infer_instance
end ElfDenotation.GapInsertion

open ElfDenotation.GapInsertion NameOnly.RuntimeCore

def sourceQualify (source : Buffer) (mode : RequestedEffects.PathMode) (path : Text) : Except String Bool := do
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
  return decide (SourceConditions source before mode path rx rw relro dyn ri wi li di sym got sectionSym poolSectionSym)

def main (args : List String) : IO Unit := do
  let [input,action,value] := args | throw (IO.userError "INPUT rpath|runpath TEXT")
  let bytes := value.toUTF8.data.toList
  if noNul : ∀ b ∈ bytes, b ≠ 0 then
    let path : Text := ⟨bytes,noNul⟩
    let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
    let mode : RequestedEffects.PathMode ← match action with
      | "rpath" => pure .rpath
      | "runpath" => pure .runpath
      | _ => throw (IO.userError "expected rpath or runpath")
    match sourceQualify source mode path with
    | .ok admitted => IO.println s!"sourceConditions={admitted}"
    | .error error => throw (IO.userError error)
  else throw (IO.userError "NUL")
