import Editor.Dynamic

namespace FirstRunpath
open Editor Header Dynamic

private def check (condition : Bool) (reason : String) : Except String Unit :=
  unless condition do throw reason

private def only (xs : Array Entry) : Except String Entry :=
  match xs.toList with | [x] => pure x | _ => throw "ambiguous or missing mapped owner"

/-- The linked program's path reader starts at its original address and reads
    STRTAB and the last RUNPATH up to DT_NULL. The loader elects its own table. -/
def realize (src path : ByteArray) : Except String ByteArray := do
  let f := format src
  check (editFormat src && (← f.read src 16 2) == 2 && (← f.read src 18 2) == 183 &&
    !path.isEmpty && !path.data.contains 0 && !cacheMarker src) "requires uncached ELF64 AArch64 EXEC"
  let (_,ps) ← Section.rows src true
  let (_,ss) ← Section.rows src false
  let scope ← Section.inSections src ss
  let dyn ← scope.lookup ".dynamic".toUTF8
  let str ← scope.lookup ".dynstr".toUTF8
  let ver ← scope.lookup? ".gnu.version_d".toUTF8
  let pd ← only (ps.filter (·.kind == 2))
  let load ← only (ps.filter fun p => p.kind == 1 && p.file.covers dyn.file)
  let relro ← only (ps.filter (·.kind == 0x6474e552))
  check (dyn.kind == 6 && pd.file == dyn.file && pd.va == dyn.va && pd.extent == pd.file.len &&
    pd.info == 6 && load.info == 6 && load.va+dyn.file.pos == dyn.va+load.file.pos &&
    relro.va == load.va && relro.file == load.file && relro.extent == load.extent) "startup mapping differs"
  let rows ← wordsIn f (dyn.file.bytes src)
  let unique := fun tag val => rows.filter (·.1 == tag) == [(tag,val)]
  check (rows.length*16 == dyn.file.len && unique 5 str.va && unique 10 str.file.len &&
    !rows.any (fun r => r.1 == 29 || r.1 == 15) &&
    ver.elim (!rows.any (·.1 == 0x6ffffffc)) (fun s => s.kind == 0x6ffffffd && unique 0x6ffffffc s.va))
    "requires linked, full DYNAMIC and an absent path"
  let pool := str.file.bytes src ++ path.push 0
  let defs := ver.elim ByteArray.empty (·.file.bytes src)
  let tableLen := (rows.length+1)*16
  let span := tableLen+defs.size+pool.size
  let start := (load.file.pos-span)/8*8
  let gap := load.file.pos-start
  let va := load.va-gap
  let worlds := pageSizes.filter (compatible ps)
  let align := max 65536 load.alignment
  let pageStart := load.file.pos/align*align
  let next := (src.size+align-1)/align*align
  let delta := next-pageStart
  check (span ≤ gap && gap ≤ load.va && start ≥ pageStart && worlds.contains 4096 &&
    worlds.all (fun q => va/q == load.va/q && start/q == load.file.pos/q) &&
    ps.all (fun p => p.kind != 1 || p.base == load.base || !(Area.mk p.va p.extent).overlaps ⟨va,gap⟩))
    "no preceding same-page space for the three observations"
  let versionVA := va+tableLen
  let poolVA := versionVA+defs.size
  let pathRow := (29,str.file.len)
  let adjusted := rows.map fun (tag,value) =>
    (tag, if tag == 5 then poolVA else if tag == 10 then pool.size else if tag == 0x6ffffffc then versionVA else value)
  let pos := delta+start
  let put := f.putWord
  let mut ws : Writes := [(pos,prefixBytes f (pathRow::adjusted) .empty ++ defs ++ pool)]
  for ((tag,_),i) in rows.zipIdx do
    let off := delta+dyn.file.pos+i*16
    if tag == 5 then ws := put off 8 poolVA :: ws
    if tag == 10 then ws := (off,prefixBytes f [pathRow] .empty) :: ws
  let phys ← f.read src (load.base+24) 8
  check (gap ≤ phys) "physical LOAD underflow"
  ws := ws ++ [put load.base 8 pos,put load.base 16 va,put load.base 24 (phys-gap),
    put load.base 32 (load.file.len+gap),put load.base 40 (load.extent+gap),put relro.base 8 (delta+relro.file.pos),
    put pd.base 8 pos,put pd.base 16 va,put pd.base 24 va,put pd.base 32 tableLen,put pd.base 40 tableLen]
  let mut anchors : Array (Option (Nat × Nat)) := #[]
  for s in ss do
    let moved := if s.base == dyn.base then some (va,pos,tableLen)
      else if s.base == str.base then some (poolVA,pos+tableLen+defs.size,pool.size)
      else if ver.any (·.base == s.base) then some (versionVA,pos+tableLen,defs.size)
      else none
    anchors := anchors.push (moved.map fun a => (s.va,a.1))
    if let some (addr,off,len) := moved then
      ws := ws ++ [put s.base 16 addr,put s.base 24 off,put s.base 32 len]
    else if s.va ≥ load.va && s.va < load.va+load.extent then
      ws := put s.base 24 (s.file.pos+delta) :: ws
  for s in ss.filter (fun s => s.kind == 2 || s.kind == 11) do
    check ((← f.read src (s.base+56) 8) == 24 && s.file.len%24 == 0) "unexpected ELF64 symbol width"
    for i in [:s.file.len/24] do
      let off := s.file.pos+i*24
      if let some (old,new) := anchors[(← f.read src (off+6) 2)]?.join then
        check ((← f.read src (off+4) 1) / 16 == 0 && (← f.read src (off+8) 8) == old) "observed object inside moved section"
        ws := put off 8 new :: ws
  let padded := src ++ ⟨Array.replicate (next-src.size) 0⟩ ++ src.extract pageStart load.file.stop
  let out := emit padded ws
  let old ← observe src
  let fresh ← observe out
  check (fresh == (.dynamic 29,path)::old && (← printPath? out) == some path) "published active observations differ"
  return out
end FirstRunpath
