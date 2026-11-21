import Patchelf.Elf.OrderedAdd
open Patchelf Elf ClassView OrderedAdd
namespace Reissue
structure Roots where
  span : Span
  roots : List Span
  names : StringRefs

def roots (b : ByteArray) : Except String Roots := do
  let v ← view b
  let some ls := v.i386Pages b | throw "requires i386 pages"
  let dyn ← v.section b ".dynamic"
  let prog := fun i => v.format.field b v.format.program (v.phBase i)
  let rel ← uniqueIndex (Array.range v.segments.size) (fun i => prog i .kind == 0x6474e552) "RELRO"
  let span : Span := ⟨prog rel .address,prog rel .fileSize⟩
  need (span.len≤4096 && span.pos≤dyn.addr && dyn.addr+dyn.file.len≤span.pos+span.len &&
    (dyn.addr-span.pos)%v.format.word==0) "no bounded source RELRO"
  let ns ← fixedRefs v b ls ⟨dyn.addr,dyn.file.len⟩ (·==1)
  let active ← v.activeRuntimeRows b dyn.addr dyn.file.len (some ls)
  let tags := active.map Prod.fst
  let mut xs := []
  for i in [:span.len/v.format.word] do
    let off := i*v.format.word
    let pos := span.pos+off
    let length := span.len-off
    if let .ok rs := v.activeRuntimeRows b pos length (some ls) then
      if !rs.all (fun r => tags.contains r.1) then continue
      if let .ok (_,pool) := v.mappedPool b ls rs then
        if (refStrings pool rs (·==1)).toOption==some ns then
          xs := ⟨pos,(rs.size+1)*v.format.dynamic.size⟩::xs
  return ⟨span,xs.reverse,ns⟩
end Reissue
