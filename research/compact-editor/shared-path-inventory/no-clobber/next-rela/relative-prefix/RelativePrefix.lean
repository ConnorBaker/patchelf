import Editor.Section

namespace Editor.RelativePrefix

open Header (Area Entry Writes le)

private def check (ok : Bool) (msg : String) : Except String Unit :=
  if ok then pure () else throw msg

/-- A comparison on original GNU AArch64 DSOs. Pack a contiguous run of
    relative relocations, checking the implicit addend at each destination. -/
def prepare (src : ByteArray) (allowNewABI : Bool := false) : Except String ByteArray := do
  let f := Header.format src
  let rd := f.read src
  check (Header.editFormat src && (← rd 18 2) == 183 && (← rd 16 2) == 3) "AArch64 DSO required"
  let (ph,ps) ← Section.rows src true
  let (sh,ss) ← Section.rows src false
  let byName := fun (n : String) => Section.namedEntry src n.toUTF8
  let pool ← byName ".dynstr"
  let rel ← byName ".rela.dyn"
  let dyn ← byName ".dynamic"
  let names ← Section.stringTable src ss
  let some p := ps.find? (fun p => p.kind == 1 && p.file.covers rel.file && p.file.covers pool.file)
    | throw "pool and RELA need one LOAD"
  check (pool.kind == 3 && rel.kind == 4 && dyn.kind == 6 && pool.file.stop ≤ rel.file.pos &&
    rel.va - pool.va == rel.file.pos - pool.file.pos && (← rd (rel.base+56) 8) == 24) "geometry"
  let mut tags : List (Nat × Nat) := []
  let mut stop := dyn.file.pos
  for i in [:dyn.file.len/16] do
    stop := dyn.file.pos+16*i
    let tag ← rd stop 8
    if tag == 0 then break
    tags := (tag,stop) :: tags
  let loc := fun (t : Nat) => (tags.lookup t).elim (Except.error s!"missing tag {t}") Except.ok
  let get := fun (t : Nat) => do rd ((← loc t)+8) 8
  check ((← get 7) == rel.va && (← get 8) == rel.file.len && (← get 9) == 24 &&
    (← get 5) == pool.va && (← get 10) == pool.file.len) "runtime and file sections disagree"
  let mut writes : Writes := []
  let mut out := src
  let mut npos := 0
  let mut nva := 0
  let mut nsize := 0
  if (tags.lookup 36).isSome then
    let some place := Header.readableTail? src ps ss [ph,sh] rel p rel.file.len false
      | throw "remaining RELA has no room"
    writes := (place.pos,rel.file.bytes src) :: place.writes
    writes := (rel.file.pos,ByteArray.mk (Array.replicate rel.file.len 0)) :: writes
    npos := place.pos
    nva := place.va
    nsize := rel.file.len
  else
    check (allowNewABI || (tags.lookup 0x6ffffffe).isNone) "existing versioned DSO has no RELR ABI promise"
    let n ← get 0x6ffffff9
    check (2 ≤ n && n*24 < rel.file.len && stop+48 ≤ dyn.file.stop &&
      (src.extract stop (stop+48)).data.all (· == 0) && sh.stop == src.size &&
      (← rd 58 2) == 64 && ss.size < 0xff00) "prefix, dynamic room or SHT"
    let mut targets : Array Nat := #[]
    for i in [:n] do
      let off := rel.file.pos+i*24
      let target ← rd off 8
      let some load := ps.find? fun q => q.kind == 1 && q.info &&& 2 != 0 && q.va ≤ target && target+8 ≤ q.va+q.file.len
        | throw "relative target needs writable file backing"
      check (target % 8 == 0 && (← rd (off+8) 8) == 1027 &&
        (← rd (load.file.pos+target-load.va) 8) == (← rd (off+16) 8) &&
        targets.back?.all (· < target)) "implicit addend or order mismatch"
      targets := targets.push target
    let first := targets[0]!
    let bitmap := targets[1:].foldl (fun b a => b ||| (1 <<< ((a-first)/8))) 1
    let encoded := if targets.back! ≤ first+63*8 then le first ++ le bitmap else
      targets.foldl (fun bytes a => bytes ++ le a) ByteArray.empty
    let some place := Header.readableTail? src ps ss [ph,sh] rel p encoded.size false
      | throw "RELR needs aligned readable space"
    npos := rel.file.pos+n*24
    nva := rel.va+n*24
    nsize := rel.file.len-n*24
    let spare := rel.file.pos+24
    check ((← rd (spare-1) 1) == 0) "expanded pool needs final NUL"
    check (allowNewABI || (ss.all fun s => s.base == rel.base || s.kind == 8 ||
      !s.file.overlaps ⟨pool.file.stop,spare-pool.file.stop⟩)) "intervening section"
    let poolSize := if allowNewABI then pool.file.len else spare-pool.file.pos
    writes := [(spare,ByteArray.mk (Array.replicate (npos-spare) 0)),
      (pool.base+32,le poolSize),((← loc 10)+8,le poolSize),
      (place.pos,encoded),((← loc 0x6ffffff9),le 36 ++ le place.va),
      (stop,le 35 ++ le encoded.size ++ le 37 ++ le 8),
      (60,le (ss.size+1) 2),(names.base+24,le (src.size+64)),
      (names.base+32,le (names.file.len+10))] ++ place.writes
    let row := le names.file.len 4 ++ le 19 4 ++ le 2 ++ le place.va ++ le place.pos ++
      le encoded.size ++ le 0 ++ le 8 ++ le 8
    out := src ++ row ++ names.file.bytes src ++ ".relr.dyn".toUTF8 ++ le 0 1
  let some relIndex := ss.findIdx? (·.base == rel.base) | throw "missing relocation index"
  for table in ss do
    if table.kind == 2 || table.kind == 11 then
      for i in [:table.file.len/24] do
        let atSym := table.file.pos+i*24
        if (← rd (atSym+6) 2) == relIndex && (← rd (atSym+4) 1) % 16 == 3 then
          writes := (atSym+8,le nva) :: writes
  return Header.emit out ([(rel.base+16,le nva),(rel.base+24,le npos),(rel.base+32,le nsize),
    ((← loc 7)+8,le nva),((← loc 8)+8,le nsize)] ++ writes)

end Editor.RelativePrefix
