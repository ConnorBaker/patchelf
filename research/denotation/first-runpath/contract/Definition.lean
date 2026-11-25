import ElfInput
import Batteries.Tactic.OpenPrivate

namespace FirstPathDefinition
open Editor Header Acquisition PackageBinding.ElfInput
open private withStrings region fetchMapped from ElfInput

/-- An enrolled global default-visibility STT_FUNC in a singleton GNU hash suffix. Each file
    elects its ordinal afresh. The result is the symbol name, version name and hash, and st_value. -/
def observe (b symbol : ByteArray) : Except String (ByteArray × ByteArray × Nat × Nat) :=
  withStrings b fun f ps _ one pool => do
    let get := fun addr width => do f.read b (← region ps addr width).pos width
    unless (← f.read b 16 2) == 2 && (← one 11) == 24 do throw "expected ELF64 executable"
    let g ← one 0x6ffffef5
    let ordinal ← get (g+4) 4
    let size := 16 + 8*(← get (g+8) 4) + 4*((← get g 4)+1)
    unless ordinal < b.size/24 do throw "invalid hash suffix"
    let table := (← region ps g size).bytes b
    let names := (Array.replicate ordinal ByteArray.empty).push symbol
    unless (← SymbolHash.observe f true table names) == .gnu (some ordinal) do
      throw "expected one name indexed by GNU hash"
    let s := (← one 6) + 24*ordinal
    let name ← StringPool.lookup pool (← get s 4)
    let shndx ← get (s+6) 2
    unless name == symbol && (← get (s+4) 2) == 0x12 && 0 < shndx && shndx < 0xff00 do
      throw "expected global default defined function"
    let index ← get ((← one 0x6ffffff0) + 2*ordinal) 2
    unless 1 < index && index < 0x8000 do throw "expected visible version"
    let start ← one 0x6ffffffc
    let walk := Versions.chain f start (2^64) (← one 0x6ffffffd) 20 fun p _ => do
      unless (← field f p 2) == 1 do throw "unexpected VERDEF revision"
      if (← field f (p+4) 2) != index then return []
      let aux ← field f (p+12) 4
      unless aux ≥ 20 && aux % 4 == 0 && (← field f (p+2) 2) == 0 do throw "unsupported VERDEF"
      return [(← field f (p+8) 4, ← field f (p+aux) 4)]
    let [(hash, offset)] ← (← fetchMapped b ps walk.run) | throw "missing or duplicate version index"
    let version ← StringPool.lookup pool offset
    unless !version.isEmpty && SymbolHash.sysvHash version == hash do throw "invalid version hash"
    return (name, version, hash, ← get (s+8) 8)
end FirstPathDefinition

def main (args : List String) : IO Unit := do
  let [src,out,control] := args | throw (IO.userError "expected original, output and collision control")
  let a ← IO.FS.readBinFile src
  let b ← IO.FS.readBinFile out
  let c ← IO.FS.readBinFile control
  let read := fun bytes => IO.ofExcept (FirstPathDefinition.observe bytes "exported_api".toUTF8)
  let x ← read a
  let y ← read b
  let z ← read c
  unless x == y && x.1 == z.1 && x.2.2 == z.2.2 && x.2.1 != z.2.1 do
    throw (IO.userError "expected exactly the linked version name to distinguish the control")
  let numeric := fun bytes => IO.ofExcept (Editor.Dynamic.retainedOperands bytes)
  let names := fun bytes => IO.ofExcept (Editor.Dynamic.observe bytes)
  unless (← numeric a) == (← numeric c) && (← names a) != (← names c) do
    throw (IO.userError "unexpected release projections on the two source files")
  for (name,version,hash,value) in [x,y,z] do
    IO.println s!"{String.fromUTF8! name} {String.fromUTF8! version} {hash} {value}"
