import Patchelf.Elf.ClassSoname
import Patchelf.Elf.VersionDefinitions

namespace Patchelf.Research.Soname
open Elf ClassView
deriving instance DecidableEq for Span

def demand (P : Prop) [Decidable P] (why : String) : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error why
end Patchelf.Research.Soname

namespace Patchelf.Research.SonameVerdef.Linked
open Elf ClassView StoredNeeded

/-- The production section-rooted definition selector followed by its normal name interpreter. -/
def observe (bs : ByteArray) : Except String VersionDefinitions := do
  let v ← view bs
  let a ← v.linkedDefinitionArea bs
  a.denote v.format bs
end Patchelf.Research.SonameVerdef.Linked

namespace Patchelf.Research.SonameVerdef.Runtime
open Elf ClassView StoredNeeded

abbrev coord := "runtime string-table coordinate"
abbrev missing := "missing tag"
abbrev origin := "DYNAMIC runtime mapping differs from its file origin"

/-- On the direct runtime profile, DT_VERDEF, DT_VERDEFNUM and DT_STRTAB/STRSZ independently
    elect their own owners. The caller supplies a bounded definition storage extent in bytes. -/
def observe (extent : Nat) (bs : ByteArray) : Except String (ByteArray × Array (Nat × ByteArray)) := do
  let v ← view bs
  need (v.i386Pages bs).isNone "expected direct runtime"
  let r ← v.directStringRole bs origin coord missing
  let va ← versionDefinitionTagValue r.rows 0x6ffffffc
  let count ← versionDefinitionTagValue r.rows 0x6ffffffd
  let tab ← v.backing bs va extent
  let rows := tab.bytes bs
  return (rows, ← definitionNames v.format rows count ⟨r.pool.bytes bs⟩)
end Patchelf.Research.SonameVerdef.Runtime
