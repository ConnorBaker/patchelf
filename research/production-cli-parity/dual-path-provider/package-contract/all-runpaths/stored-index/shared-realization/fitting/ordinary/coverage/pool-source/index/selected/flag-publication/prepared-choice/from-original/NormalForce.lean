import PreparedMove
import RoutePrepared
import ClassMiss
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image CLI PackageRpath.Publication
namespace Moved.Publication

def Normal (src raw out : ByteArray) (pe : ParsedElf) : Prop :=
  ∀ (dest file : String) (opts : Options) (w v : Void IO.RealWorld),
    let a := forceArgs raw dest #[file]
    opts.forceRpath=true → opts.pageSize=none → IO.FS.readBinFile ⟨file⟩ w=.ok src v →
    flagFile a opts ⟨file⟩ w = earlierActions a opts ⟨file⟩ src pe
      (do writeOutput (opts.outputPath.getD ⟨file⟩) out; warnKeptSymbol src out) v

def normal (src raw : ByteArray) : E {r : Requested.Result src raw //
    ∃ pe, parse src=.ok pe ∧ Requested.validation r.move.clean=.ok r.move.clean ∧
      (src[4]?=some 2 ∧ src[5]?=some 1 ∧ src[18]?=some 183) ∧ Normal src raw r.move.clean pe} := do
  let ⟨r,selected⟩ ← planned src raw
  let ⟨classed⟩ ← blockedClass src raw r.move.before r.move.original (Requested.present r.move)
  let ⟨pe,original⟩ ← getRead ((parse src).mapError reprStr)
  let ⟨(),names⟩ ← getRead (commandSectionNames pe.elf)
  let ⟨spec⟩ ← demand (src[4]?=some 2 ∧ src[5]?=some 1 ∧ src[16]?=some 3 ∧ src[17]?=some 0 ∧
      src[18]?=some 183 ∧ src[19]?=some 0 ∧ raw.isEmpty=false ∧ raw.data.contains 0=false ∧ pe.elf.header.objType=3)
      "expected ordinary native AArch64 ELF64 DSO and nonempty counted path"
  return ⟨r,by
    obtain ⟨q,parsed,valid,ready⟩ := selected
    rw [parsed] at original
    cases Except.ok.inj original
    obtain ⟨cls,little,kind,hi,arch,hi',nz,plain,et⟩ := spec
    refine ⟨pe,parsed,valid,⟨cls,little,arch⟩,?_⟩
    intro d f opts w v _ force page read
    obtain ⟨_,c⟩ := classed
    have zero : (0 : UInt8) ∉ raw.data := by simpa using plain
    have movable : movablePath? (forceArgs raw d #[f]) opts src=some raw := by
      simp [movablePath?,forceArgs,FlagArgs.ordinaryPathSet,FlagArgs.has,FlagArgs.pathValue,
        List.lookup,guard,cls,little,kind,hi,arch,hi',nz,zero,force]
    exact oncePrepared src raw d f opts pe w v read cls little force page movable c parsed names et
      (ready d #[f] opts ⟨f⟩ force)⟩
end Moved.Publication
