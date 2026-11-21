import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView

namespace PackageRows

/-- Apply to the native decoder's first-stop output only. The physical extent must
    already fit and contain whole rows, since the native scalar loads default to zero. -/
def active? (rows : Array DynEntry) : Option (Array DynEntry) := do
  let stop ← rows.back?
  guard (stop.tag == .null)
  return rows.pop

theorem stopped (rows : Array DynEntry) (v : UInt64) :
    active? (rows.push ⟨.null,v⟩) = some rows := by simp [active?,guard]

theorem lastName (rows : Array DynEntry) (pool : StringTable) (v : UInt64) (k : DynTag)
    (named : (.null == k) = false) :
    ((rows.push ⟨.null,v⟩).findRev? (·.tag == k)).bind (fun r => pool.lookup r.value.toNat) =
      (rows.findRev? (·.tag == k)).bind (fun r => pool.lookup r.value.toNat) := by
  rw [Array.findRev?_push_of_neg (by simpa using named)]

private def row (tag value : UInt64) := Writer.writeU64 tag ++ Writer.writeU64 value
private def numbers (rs : Array DynEntry) := rs.map (fun e => (e.tag.encodeU64.toNat,e.value.toNat))
private def views (b : ByteArray) (n : Nat) := do
  guard (n*16 ≤ b.size)
  (active? (Decode.decodeDynamic b 0 n)).map numbers

def check : Except String Unit := do
  let f : Format := ⟨true,false⟩
  for v in [9,91] do
    let b := row 14 3 ++ row 15 3 ++ row 14 3 ++ row 0 v ++ row 1 18
    unless views b 5 == some (← f.rows b ⟨0,b.size⟩) do throw "active rows disagree"
    unless b[56]? == some v.toUInt8 do throw "raw byte is independently readable"
  let b := row 14 3 ++ row 15 3
  unless (views b 2).isNone && (views b 3).isNone do throw "fabricated termination"
  unless views (row 0 91) 1 == some #[] do throw "terminated empty table"

end PackageRows
#eval show IO Unit from IO.ofExcept PackageRows.check
