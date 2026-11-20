import Patchelf.Elf.ClassPathSlot
namespace Patchelf.Elf.ClassView
private def precedingPathStorage (v w : View) (src dst : ByteArray) : Except String Unit := do
  let f := v.format
  let dyn ← v.section src ".dynamic"
  let active ← f.rows src dyn.file
  let keep := fun (addr len : Nat) => do
    let old ← v.backing src addr len
    let new ← w.backing dst addr len
    need (old.bytes src == new.bytes dst) "retained mapped bytes changed"
    return old.bytes src
  let syms ← versionDefinitionTagValue active 6
  let ix ← uniqueIndex v.sections (·.kind == 11) "dynamic symbol table"
  let some table := v.sections[ix]? | throw "missing dynamic symbol table"
  need (table.link == dyn.link && table.addr == syms && table.file.len == f.symbol.size &&
    (← versionDefinitionTagValue active 11) == f.symbol.size &&
    (← v.backing src syms f.symbol.size) == table.file &&
    (← keep syms f.symbol.size).data.all (· == 0)) "path growth requires only the null dynamic symbol"
  for (tag,val) in active do
    if tag == 4 || tag == 0x6ffffef5 then
      let hdr ← v.backing src val (if tag == 4 then 8 else 16)
      let get := fun n => f.read src (hdr.pos+n) 4
      need (get 0 > 0 && get 4 == 1 && (tag == 4 || get 8 > 0)) "unsupported empty hash table"
      let buckets := if tag == 4 then 8 else 16 + f.word * get 8
      let extent := buckets + 4*(get 0 + if tag == 4 then 1 else 0)
      let area ← keep val extent
      need ((area.extract buckets extent).data.all (· == 0)) "runtime hash selects a dynamic symbol"
    else
      need ([1,5,6,10,11,14,15,29,30,0x6ffffffb].contains tag ||
        (tag == 21 && val == 0) ||
        (!f.wide && !f.msb && f.field src f.header 0 .machine == 3 &&
          [17,18,19,35,36,37,0x6ffffffa].contains tag) ||
        (tag == 0x70000003 && f.field src f.header 0 .machine == 21))
        "uninterpreted source dynamic role in path growth"
  for s in v.sections do
    if s.kind == 2 || s.kind == 11 then
      for i in [:s.file.len/f.symbol.size] do
        let sym := f.field src f.symbol (s.file.pos+i*f.symbol.size)
        let kind := sym .info % 16
        if sym .link != 0 && kind != 3 && kind != 4 && kind != 6 then
          let addr := sym .value
          let len := max 1 (sym .fileSize)
          if sym .fileSize > 0 || (v.backing src addr len).isOk then
            discard <| keep addr len

theorem previousReader (v w : View) (src dst : ByteArray) :
    retainedPathStorage v w src dst = precedingPathStorage v w src dst := by
  simp [retainedPathStorage, precedingPathStorage, emptySymbolHash, bind_assoc]
  rfl
end Patchelf.Elf.ClassView
#print axioms Patchelf.Elf.ClassView.previousReader
