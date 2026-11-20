import CompactNeed
open Patchelf.Elf Reader Writer Encoder ResolutionCache
private def fact (P : Prop) [Decidable P] : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error "original count/rank resource declined"
private def certify (e : ElfFile) (src row : ByteArray) (n p : Nat) : Except String (PLift
    (∃ removed : n < e.sections.size, ∃ b, compactRow e src row n p = .ok (true,b) ∧ readU32 b 44 = readU32 row 44 ∧
      (e.sections.eraseIdx n removed)[(readU32 b 40).toNat]? = e.sections[(readU32 row 40).toNat]?)) := do
  let ⟨room⟩ ← fact (48 ≤ row.size)
  let ⟨kind⟩ ← fact (readU32 row 4 = 0x6ffffffe)
  let ⟨positive⟩ ← fact (0 < n)
  let ⟨removed⟩ ← fact (n < e.sections.size)
  let ⟨count⟩ ← fact (readU64 row 8 &&& 0x40 = 0 ∨ (readU32 row 44).toNat < n)
  let ⟨other⟩ ← fact ((readU32 row 40).toNat ≠ n)
  return ⟨removed,compactRow_verneed_referent e src row n p room kind positive removed count other⟩
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let pe ← IO.ofExcept ((parse src).mapError reprStr)
    let some (n,_) ← IO.ofExcept (cacheOwner src pe.elf) | throw (IO.userError "no cache")
    let p := pe.elf.header.shoff.val+2*64
    let row := src.extract p (p+64)
    let (ok,b) ← IO.ofExcept (compactRow pe.elf src row n p)
    IO.println s!"{file.splitOn "/" |>.getLast!}: source-certificate={(certify pe.elf src row n p).isOk} actual-allowed={ok} count={readU32 row 44}/{readU32 b 44} link={readU32 row 40}/{readU32 b 40} removed={n}"
