import Room
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Research.ProductionInsertion

private def witness (src : ByteArray) (text : ByteArray) : Except String String := do
  let v ← view src
  let pool ← v.section src ".dynstr"
  let sec ← uniqueIndex v.sections (· == pool) "dynamic string pool"
  let prog := fun i => v.format.field src v.format.program (v.phBase i)
  let owners := v.segments.zipIdx.filterMap fun (p,i) =>
    if p.kind == 1 && pool.addr ≥ prog i .address &&
        pool.addr + pool.file.len ≤ prog i .address + p.file.len &&
        p.file.pos + pool.addr == pool.file.pos + prog i .address then some i else none
  let #[load] := owners | throw "expected one mapped pool"
  let owner := prog load
  let cut := owner .offset + owner .fileSize
  let pos := Layout.roundUp cut (max 1 (v.format.field src v.format.sectionTable (v.shBase sec) .alignment))
  let area := Span.mk cut (pos + pool.file.len + text.size + 1 - cut)
  if yes : ZeroRoom v src area then
    let certified : { advance : Nat // makeRoom v src src area 4096 = .ok (advance,src) } :=
      ⟨0, zero_room v src src area 4096 yes⟩
    let (shift,out) ← makeRoom v src src area 4096
    need (shift == certified.val && out == src) "placement differs"
    let marked := src.set! cut 1
    need (!decide (ZeroRoom v marked area)) "changed byte still admitted"
    let (other,_) ← makeRoom v marked marked area 4096
    need (other != 0) "foreign byte was overwritten"
    return s!"cut={cut} destination={pos} extent={area.len} advance={shift}; a nonzero byte changes advance to {other}"
  throw "source lacks this zero interval"

def main (args : List String) : IO Unit := do
  let [path,text] := args | throw <| IO.userError "usage: SourceRoom ELF REQUEST"
  IO.println (← IO.ofExcept (witness (← IO.FS.readBinFile path) text.toUTF8))
