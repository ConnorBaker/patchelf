import ElfTheory.NeededRead
import Editor.Linkage

namespace ElfTheory.RelocationTargets
open Editor.Header Acquisition

def globTag (machine : Nat) := if machine == 62 then 6 else if machine == 183 then 1025 else 0

private def require (ok : Bool) : Reading Unit := unless ok do throw "unsupported or mutable relocation"

/-- The load bias for a fixed main executable in the ordinary Linux i386 world.
    A position-independent image can be placed at a runtime-selected address. -/
def bias (kind : Nat) : Option (BitVec 32) := if kind == 2 then some 0 else none

/-- Each loader binding has its own inputs, slot and dependent reads. RELATIVE uses B+A.
    An i386 lazy JMP_SLOT can enter the original PLT before its resolved value becomes S. -/
def reading (fileSize : Nat) (f : Format) (machine : Nat) (ps : Array Entry)
    (rows : List (Nat × Nat)) (dyn : Entry) : Reading (List Area × List (Area × List Area)) := do
  let vals := NeededRead.values rows
  let one := fun tag => Editor.Dynamic.Linkage.unique (vals tag) "ambiguous relocation field"
  let w := f.width
  let main := f.pick 17 7
  let stride := f.pick 8 24
  let cut := f.pick 256 (2^32)
  require (!f.big && if f.wide then [62,183].contains machine else machine == 3)
  let has := fun t => !(vals t).isEmpty
  require (![f.pick 7 17,f.pick 8 18,f.pick 9 19,f.pick 0x6ffffff9 0x6ffffffa,0x6000000f,0x60000010,0x60000011,0x60000012].any has)
  let relative := if machine == 183 then 1027 else 8
  let glob := f.pick 6 (globTag machine)
  let jump := glob+1
  require (f.wide || ![35,36,37].any has)
  let (rt,packed) ← Editor.Dynamic.Linkage.packedReads f ps (pageSizes.filter (compatible ps)) machine has one fun va => do
    NeededRead.relativeReferent f ps ⟨← one 5,← one 10⟩ va
  let mut tables := rt.toList
  let mut destinations := packed.destinations
  let mut referents := packed.ranges
  let mut symbols := []
  -- Ordinary glibc, with profiling and audit hooks absent. The caller may request eager binding.
  let mayLazy := f.wide || ((vals 24).isEmpty && (vals 30).getLastD 0 &&& 8 == 0 &&
    (vals 0x6ffffffb).getLastD 0 &&& 1 == 0)
  if mayLazy && !(vals 23).isEmpty then
    let got ← one 3
    require (got+3*w ≤ f.limit)
    if !f.wide then
      let control ← NeededRead.mapped ps (got+w) w
      require (control.stop ≤ fileSize)
      require ((← field f control.pos w) == 0)
    let hooks := Area.mk (got+w) (2*w) -- Resolver setup precedes RELR in the lazy loader.
    require (packed.destinations.all (!hooks.overlaps ·))
    destinations := hooks :: destinations
  for (ptr,size,ent,expected) in [(main,main+1,main+2,stride),(23,2,20,main)] do
    let counts := if ptr == main then vals (f.pick 0x6ffffffa 0x6ffffff9) else []
    if [ptr,size,ent].all (fun t => (vals t).isEmpty) && counts.isEmpty then continue
    let va ← one ptr
    let len ← one size
    let relatives ← match counts with | [] => pure 0 | [n] => pure n | _ => throw "ambiguous relative count"
    require ((← one ent) == expected && len%stride == 0 && relatives ≤ len/stride)
    if len == 0 then continue
    let a ← NeededRead.mapped ps va len
    require (a.stop ≤ fileSize && (!f.wide || !a.overlaps dyn.file))
    tables := (⟨va,a.len⟩,a) :: tables
    for i in [:len/stride] do
      let p := a.pos+stride*i
      let info ← field f (p+w) w
      let k := info % cut
      let copy := machine == 183 && k == 1024
      let symbol := k == glob || (machine == 183 && k == 257)
      require (i ≥ relatives || info == relative)
      if k == 0 then continue
      let dest ← field f p w
      let mut symSize := 0
      let addend ← if f.wide then field f (p+2*w) w else pure 0
      if k == relative then
        require (ptr == main && info == relative)
        if f.wide then referents := ⟨addend,1⟩ :: referents
      else
        require ((if ptr == main then symbol || copy else k == jump) && addend == 0)
        let ordinal := info / cut
        require (k != 257 || ordinal != 0)
        if copy then require (ordinal != 0 && (← field f 16 2) == 2)
        if (!f.wide || symbol || copy) && ordinal != 0 then
          let sym ← one 6
          let entry := f.pick 16 24
          require ((← one 11) == entry)
          let row ← NeededRead.mapped ps (sym+entry*ordinal) entry
          require (row.stop ≤ fileSize)
          tables := (⟨sym+entry*ordinal,row.len⟩,row) :: tables
          let owner ← field f (row.pos+f.pick 14 6) 2
          let infoByte ← field f (row.pos+f.pick 12 4) 1
          if copy then require (owner != 0 && [1,2].contains (infoByte/16) && infoByte%16 == 1)
          if owner != 0 then
            require (k != 257 && owner < 0xff00 && infoByte%16 != 10) -- IFUNC computes a target at startup.
            let address ← field f (row.pos+w) w
            let size ← field f (row.pos+2*w) w
            if copy then require (address == dest)
            symSize := size
            let memory := Area.mk address (max 1 size)
            symbols := (memory, fileReaders ps [memory]) :: symbols
      let width ← liftExcept (Editor.Dynamic.Linkage.relocWidth f machine k symSize)
      require (dest+width ≤ f.limit)
      if !f.wide && (k == relative || (mayLazy && ptr != main)) then
        let cell ← NeededRead.mapped ps dest w
        let location := Area.mk dest w
        require (cell.stop ≤ fileSize && !location.overlaps ⟨dyn.va,dyn.file.len⟩ && destinations.all (!location.overlaps ·))
        let old ← field f cell.pos w
        if k == relative then
          referents := ⟨old,1⟩ :: referents
          if bias (← field f 16 2) == some 0 then
            referents := ⟨dest,w⟩ :: referents
            continue
      destinations := ⟨dest,width⟩ :: destinations
  let slots := fileReaders ps destinations
  let inputs := tables.map Prod.snd
  let active := if f.wide then dyn.file else ⟨dyn.va,dyn.file.len⟩
  let records := if f.wide then inputs else tables.map Prod.fst
  require ((f.wide || records.all (!active.overlaps ·)) && (if f.wide then slots else destinations).all
    (fun s => !s.overlaps active && records.all (!s.overlaps ·)))
  return (inputs ++ slots ++ fileReaders ps referents,symbols)

def protect? (src : ByteArray) (f : Format) (machine : Nat) (ps : Array Entry)
    (rows : List (Nat × Nat)) (dyn : Entry) := do
  let (fixed,symbols) ← ((reading src.size f machine ps rows dyn).run.run src).toOption
  return fixed ++ symbols.flatMap Prod.snd

end ElfTheory.RelocationTargets
