import DirectSlotProjection
namespace ElfDenotation.DirectSlot
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore NameOnly.RuntimeCore StrippedRemoval
open RequestedEffects DirectSpecification PathOrderProjection

private def fact (p : Prop) [Decidable p] (error : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error error

/-- Compute the existing source witness and apply its public projected correctness theorem.
The existential target is erased. Every failure branch below depends only on source reads. -/
def certify (src : Buffer) (mode : PathMode) (text : Text) : Except String (PLift
    (∃ before : DirectBoundary.Boundary src, DirectBoundary.readBoundary src=.ok before ∧
      ∃ dst entries, candidate src mode text=.ok dst ∧ runtimeEntries dst=.ok entries ∧
        observe entries=observe (pathMeaning (some (mode,text)) (entriesMeaning before.image)))) := do
  let ⟨before,source⟩ ← MonadAttach.attach (DirectBoundary.readBoundary src)
  let rows := before.image.dynamic.rows
  let off := position before rows.length
  let ⟨paths⟩ ← fact (rows.all (fun r => r.1.val != 15 && r.1.val != 29) = true) "source has an active path"
  let ⟨pt⟩ ← fact ((rows.length+2)*16 ≤ before.image.layout.program.fileSize.val) "insufficient source PT_DYNAMIC capacity"
  let ⟨sh⟩ ← fact ((rows.length+2)*16 ≤ SectionVersions.field before.image.layout.sectionRow .fileSize) "insufficient source SHT_DYNAMIC capacity"
  let ⟨first,one⟩ ← MonadAttach.attach (((Schema.readRow before.image.order (dynamic .elf64) off).run src).value)
  let ⟨next,two⟩ ← MonadAttach.attach (((Schema.readRow before.image.order (dynamic .elf64) (off+16)).run src).value)
  let ⟨zeros⟩ ← fact (first.1.val=0 ∧ next.1.val=0) "expected two source terminators"
  let ⟨residual,name⟩ ← MonadAttach.attach (readText src before.image.dynamic.pool.offset before.image.dynamic.pool.size first.2.1.val)
  let ⟨same⟩ ← fact (residual=text) "residual text differs"
  let ⟨got,readGot⟩ ← MonadAttach.attach (RuntimeGOT.observe src)
  let ⟨safe⟩ ← fact ((guardRanges before got.got).all (fun (start,len) => len == 0 || decide (Apart start len off 8))=true)
    "source range overlaps candidate tag"
  let evidence : Available before text first next got := {
    pathless := by simpa only [List.all_eq_true,Bool.and_eq_true,bne_iff_ne] using paths
    runtimeCapacity := pt, sectionCapacity := sh, slot := one, following := two, zeros := zeros
    referent := same ▸ name, gotRead := readGot
    clear := by simpa only [List.all_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] using safe }
  return ⟨before,source,projected source mode evidence⟩
end ElfDenotation.DirectSlot

open ElfDenotation Growth LocalRoles RoleCore
def main (args : List String) : IO Unit := do
  let [input,which,value] := args | throw (IO.userError "INPUT rpath|runpath TEXT")
  let mode : RequestedEffects.PathMode ← match which with
    | "rpath" => pure .rpath | "runpath" => pure .runpath | _ => throw (IO.userError "unknown mode")
  let bytes := value.toUTF8.data.toList
  if clean : ∀ b ∈ bytes, b ≠ 0 then
    let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
    let _ ← IO.ofExcept (DirectSlot.certify src mode ⟨bytes,clean⟩)
    IO.println "source witness accepted"
  else throw (IO.userError "embedded NUL")
