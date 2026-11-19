import RuntimePoolText
namespace ElfDenotation.RuntimeNewText
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedDynamicFormat
open RuntimeTrailingRemoval

def set (source : Buffer) (text : RoleCore.Text) : Except String Buffer := do
  let (order,h) ← runtimeHeader source
  let programs ← readPrograms source order h
  let payload ← SharedDynamicFormat.decode owners source order programs
  let [owner] := programs.filter (fun p => p.kind.val == 2) | throw "expected one runtime DYNAMIC"
  require (payload.rows.all retained) "source already has a path"
  require (decide (text.val.length+1 ≤ payload.pool.size)) "new text does not fit pool"
  let index := payload.pool.size-(text.val.length+1)
  let position := payload.pool.offset+index
  let base := owner.offset.val+payload.rows.length*16
  require (decide (index < 256^8 ∧ payload.rows.length+1 < owner.fileSize.val/16)) "new row resources"
  require (decide (64 ≤ position ∧ Apart h.phoff.val (h.phnum.val*56) position (text.val.length+1) ∧
    Apart owner.offset.val owner.fileSize.val position (text.val.length+1) ∧
    64 ≤ base ∧ Apart h.phoff.val (h.phnum.val*56) base 16 ∧
    Apart payload.pool.offset payload.pool.size base 16)) "new writes overlap runtime structure"
  require ((List.range (text.val.length+1)).all (fun i => source.byte (position+i) == 0)) "tail is occupied"
  require (payload.entries.all (fun entry => match entry.text with
    | none => true
    | some old => decide (Apart (payload.pool.offset+entry.row.2.1.val) (old.val.length+1)
        position (text.val.length+1)))) "new text overlaps retained string"
  let next ← ((Schema.readRow order (dynamic .elf64) (base+16)).run source).value
  require (next.1.val == 0) "no following source terminator"
  if fi : index < 256^8 then
    if ft : position+(text.val.length+1) ≤ source.size then
      if fr : base+16 ≤ source.size then
        let staged := RuntimePoolText.write source position text ft
        let row : NameOnly.RuntimeCore.Dynamic := (⟨29,by decide⟩,⟨index,fi⟩,())
        return (⟨base⟩ : Span 16).update staged fr ((Schema.interpret order (dynamic .elf64)).symm row)
      else throw "path row outside source"
    else throw "text outside source"
  else throw "path index overflow"
end ElfDenotation.RuntimeNewText
