import ElfTheory.NeededRead

namespace ElfTheory.RelocationTargets
open Editor.Header

/-- Original file observations of ordinary ELF64 RELA and PLT relocations. A
    RELATIVE addend enrolls the addressed byte. Its eventual user's extent is
    independent. Unknown write operations and mutable relocation tables refuse. -/
def protect? (src : ByteArray) (f : Format) (machine : Nat) (ps : Array Entry)
    (rows : List (Nat × Nat)) (dyn : Entry) : Option (List Area) := do
  let vals := NeededRead.values rows
  let one := fun tag => match vals tag with | [v] => some v | _ => none
  guard (f.wide && !f.big && [62,183].contains machine)
  guard (![17,18,19,35,36,37,0x6ffffffa,0x6000000f,0x60000010,0x60000011,0x60000012].any
    fun tag => !(vals tag).isEmpty)
  let relative := if machine == 62 then 8 else 1027
  let glob := if machine == 62 then 6 else 1025
  let jump := if machine == 62 then 7 else 1026
  let mut tables := []
  let mut destinations := []
  let mut referents := []
  if !(vals 23).isEmpty then
    let got ← one 3
    guard (got+24 ≤ 2^64)
    destinations := [⟨got+8,16⟩] -- The lazy resolver initializes GOT[1] and GOT[2].
  for (ptr,size,ent,expected) in [(7,8,9,24),(23,2,20,7)] do
    let counts := if ptr == 7 then vals 0x6ffffff9 else []
    if [ptr,size,ent].all (fun t => (vals t).isEmpty) && counts.isEmpty then continue
    let va ← one ptr
    let len ← one size
    let relatives ← match counts with | [] => some 0 | [n] => some n | _ => none
    guard (one ent == some expected && len%24 == 0 && relatives ≤ len/24)
    if len == 0 then continue
    let a ← ((NeededRead.mapped ps va len).run.run src).toOption
    guard (a.stop ≤ src.size && !a.overlaps dyn.file)
    tables := a :: tables
    for i in [:len/24] do
      let p := a.pos+24*i
      let info ← (f.read src (p+8) 8).toOption
      let k := info % 2^32
      guard (i ≥ relatives || info == relative)
      if k == 0 then continue
      let addend ← (f.read src (p+16) 8).toOption
      if k == relative then
        guard (ptr == 7 && info == relative)
        referents := ⟨addend,1⟩ :: referents
      else guard (k == (if ptr == 7 then glob else jump) && addend == 0)
      let dest ← (f.read src p 8).toOption
      guard (dest+8 ≤ 2^64)
      destinations := ⟨dest,8⟩ :: destinations
  let slots := fileReaders ps destinations
  guard (slots.all fun s => !s.overlaps dyn.file && tables.all (!s.overlaps ·))
  return tables ++ slots ++ fileReaders ps referents

end ElfTheory.RelocationTargets
