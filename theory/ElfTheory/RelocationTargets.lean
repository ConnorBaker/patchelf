import ElfTheory.NeededRead

namespace ElfTheory.RelocationTargets
open Editor.Header Acquisition

def globTag (machine : Nat) := if machine == 62 then 6 else if machine == 183 then 1025 else 0

private def require (ok : Bool) : Reading Unit := unless ok do throw "unsupported or mutable relocation"

/-- Original file observations of ordinary ELF64 RELA and PLT relocations. A
    RELATIVE addend enrolls its addressed byte. A locally defined ordinary
    GLOB_DAT symbol enrolls its declared extent or its first byte at unknown size.
    The installation can interpose another definition. Mutable inputs refuse. -/
def reading (fileSize : Nat) (f : Format) (machine : Nat) (ps : Array Entry)
    (rows : List (Nat × Nat)) (dyn : Entry) : Reading (List Area × List (Area × List Area)) := do
  let vals := NeededRead.values rows
  let one := fun tag => match vals tag with | [v] => pure v | _ => throw "ambiguous relocation field"
  require (f.wide && !f.big && [62,183].contains machine)
  require (![17,18,19,35,36,37,0x6ffffffa,0x6000000f,0x60000010,0x60000011,0x60000012].any
    fun tag => !(vals tag).isEmpty)
  let relative := if machine == 62 then 8 else 1027
  let glob := globTag machine
  let jump := if machine == 62 then 7 else 1026
  let mut tables := []
  let mut destinations := []
  let mut referents := []
  let mut symbols := []
  if !(vals 23).isEmpty then
    let got ← one 3
    require (got+24 ≤ 2^64)
    destinations := [⟨got+8,16⟩] -- The lazy resolver initializes GOT[1] and GOT[2].
  for (ptr,size,ent,expected) in [(7,8,9,24),(23,2,20,7)] do
    let counts := if ptr == 7 then vals 0x6ffffff9 else []
    if [ptr,size,ent].all (fun t => (vals t).isEmpty) && counts.isEmpty then continue
    let va ← one ptr
    let len ← one size
    let relatives ← match counts with | [] => pure 0 | [n] => pure n | _ => throw "ambiguous relative count"
    require ((← one ent) == expected && len%24 == 0 && relatives ≤ len/24)
    if len == 0 then continue
    let a ← NeededRead.mapped ps va len
    require (a.stop ≤ fileSize && !a.overlaps dyn.file)
    tables := a :: tables
    for i in [:len/24] do
      let p := a.pos+24*i
      let info ← field f (p+8) 8
      let k := info % 2^32
      require (i ≥ relatives || info == relative)
      if k == 0 then continue
      let addend ← field f (p+16) 8
      if k == relative then
        require (ptr == 7 && info == relative)
        referents := ⟨addend,1⟩ :: referents
      else
        require (k == (if ptr == 7 then glob else jump) && addend == 0)
        let ordinal := info / 2^32
        if k == glob && ordinal != 0 then
          let sym ← one 6
          require ((← one 11) == 24)
          let row ← NeededRead.mapped ps (sym+24*ordinal) 24
          require (row.stop ≤ fileSize)
          tables := row :: tables
          let owner ← field f (row.pos+6) 2
          let infoByte ← field f (row.pos+4) 1
          if owner != 0 then
            require (owner < 0xff00 && infoByte%16 != 10) -- IFUNC computes a target at startup.
            let address ← field f (row.pos+8) 8
            let size ← field f (row.pos+16) 8
            let memory := Area.mk address (max 1 size)
            symbols := (memory, fileReaders ps [memory]) :: symbols
      let dest ← field f p 8
      require (dest+8 ≤ 2^64)
      destinations := ⟨dest,8⟩ :: destinations
  let slots := fileReaders ps destinations
  require (slots.all fun s => !s.overlaps dyn.file && tables.all (!s.overlaps ·))
  return (tables ++ slots ++ fileReaders ps referents,symbols)

def protect? (src : ByteArray) (f : Format) (machine : Nat) (ps : Array Entry)
    (rows : List (Nat × Nat)) (dyn : Entry) := do
  let (fixed,symbols) ← ((reading src.size f machine ps rows dyn).run.run src).toOption
  return fixed ++ symbols.flatMap Prod.snd

end ElfTheory.RelocationTargets
