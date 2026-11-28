import ElfTheory.NeededRead

namespace ElfTheory.RelocationTargets
open Editor.Header Acquisition

def globTag (machine : Nat) := if machine == 62 then 6 else if machine == 183 then 1025 else 0

private def require (ok : Bool) : Reading Unit := unless ok do throw "unsupported or mutable relocation"

/-- The load bias for a fixed main executable in the ordinary Linux i386 world.
    A position-independent image can be placed at a runtime-selected address. -/
def bias (kind : Nat) : Option (BitVec 32) := if kind == 2 then some 0 else none

/-- Each loader binding has its own inputs, slot and dependent reads. RELATIVE uses B+A.
    An i386 lazy JMP_SLOT can enter the original PLT before its resolved value becomes S. -/
private def scan {Input : Type} (input : Nat → Area → Input)
    (finish : List Input → List Area → List Area → Bool × List Area) (fileSize : Nat) (f : Format) (machine : Nat) (ps : Array Entry)
    (rows : List (Nat × Nat)) (dyn : Entry) : Reading (List Area × List (Area × List Area)) := do
  let vals := NeededRead.values rows
  let one := fun tag => match vals tag with | [v] => pure v | _ => throw "ambiguous relocation field"
  let w := f.width
  let main := f.pick 17 7
  let stride := f.pick 8 24
  let cut := f.pick 256 (2^32)
  require (!f.big && if f.wide then [62,183].contains machine else machine == 3)
  require (![f.pick 7 17,f.pick 8 18,f.pick 9 19,35,36,37,f.pick 0x6ffffff9 0x6ffffffa,0x6000000f,0x60000010,0x60000011,0x60000012].any
    fun tag => !(vals tag).isEmpty)
  let relative := if machine == 183 then 1027 else 8
  let glob := f.pick 6 (globTag machine)
  let jump := glob+1
  let mut tables := []
  let mut destinations := []
  let mut referents := []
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
    destinations := [⟨got+w,2*w⟩] -- The lazy resolver initializes GOT[1] and GOT[2].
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
    tables := input va a :: tables
    for i in [:len/stride] do
      let p := a.pos+stride*i
      let info ← field f (p+w) w
      let k := info % cut
      let symbol := k == glob || (machine == 183 && k == 257)
      require (i ≥ relatives || info == relative)
      if k == 0 then continue
      let addend ← if f.wide then field f (p+2*w) w else pure 0
      if k == relative then
        require (ptr == main && info == relative)
        if f.wide then referents := ⟨addend,1⟩ :: referents
      else
        require ((if ptr == main then symbol else k == jump) && addend == 0)
        let ordinal := info / cut
        require (k != 257 || ordinal != 0)
        if (!f.wide || symbol) && ordinal != 0 then
          let sym ← one 6
          let entry := f.pick 16 24
          require ((← one 11) == entry)
          let row ← NeededRead.mapped ps (sym+entry*ordinal) entry
          require (row.stop ≤ fileSize)
          tables := input (sym+entry*ordinal) row :: tables
          let owner ← field f (row.pos+f.pick 14 6) 2
          let infoByte ← field f (row.pos+f.pick 12 4) 1
          if owner != 0 then
            require (k != 257 && owner < 0xff00 && infoByte%16 != 10) -- IFUNC computes a target at startup.
            let address ← field f (row.pos+w) w
            let size ← field f (row.pos+2*w) w
            let memory := Area.mk address (max 1 size)
            symbols := (memory, fileReaders ps [memory]) :: symbols
      let dest ← field f p w
      require (dest+w ≤ f.limit)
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
      destinations := ⟨dest,w⟩ :: destinations
  let slots := fileReaders ps destinations
  let (stable,inputs) := finish tables destinations slots
  require stable
  return (inputs ++ slots ++ fileReaders ps referents,symbols)

def reading (fileSize : Nat) (f : Format) (machine : Nat) (ps : Array Entry)
    (rows : List (Nat × Nat)) (dyn : Entry) : Reading (List Area × List (Area × List Area)) :=
  let stable := fun (dyn : Area) (tables writes : List Area) =>
    writes.all fun s => !s.overlaps dyn && tables.all (!s.overlaps ·)
  if f.wide then
    scan (fun _ file => file) (fun ts _ slots => (stable dyn.file ts slots,ts)) fileSize f machine ps rows dyn
  else
    let active := Area.mk dyn.va dyn.file.len
    scan (fun va file => (Area.mk va file.len,file))
      (fun ts writes _ => ((ts.map Prod.fst).all (!active.overlaps ·) && stable active (ts.map Prod.fst) writes,ts.map Prod.snd))
      fileSize f machine ps rows dyn

def protect? (src : ByteArray) (f : Format) (machine : Nat) (ps : Array Entry)
    (rows : List (Nat × Nat)) (dyn : Entry) := do
  let (fixed,symbols) ← ((reading src.size f machine ps rows dyn).run.run src).toOption
  return fixed ++ symbols.flatMap Prod.snd

end ElfTheory.RelocationTargets
