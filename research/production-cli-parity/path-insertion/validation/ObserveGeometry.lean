import Publication
open Patchelf.Elf Patchelf.Elf.Layout Patchelf.Research.ProductionInsertion

private def checked {α : Type} (x : Except ParseError α) : IO α :=
  match x with
  | .ok a => pure a
  | .error e => throw <| IO.userError (reprStr e)

private def observe (a b : ByteArray) : IO Unit := do
  let e := (← checked (parse a)).elf
  let f := (← checked (parse b)).elf
  let some pi := e.dynstrIdx | throw <| IO.userError "missing pool"
  let some di := e.dynamicIdx | throw <| IO.userError "missing dynamic"
  let some pool := (if h : pi < e.sections.size then some (⟨pi,h⟩ : Fin e.sections.size) else none) | throw <| IO.userError "pool index"
  let some dyn := (if h : di < e.sections.size then some (⟨di,h⟩ : Fin e.sections.size) else none) | throw <| IO.userError "dynamic index"
  let p := e.sections[pool]
  let [owner] := (List.finRange e.phdrs.size).filter fun i =>
      let h : ProgramHeader := e.phdrs[i]
      h.type == PhType.PT_LOAD && h.vaddr.val ≤ p.addr.val &&
      p.addr.val+p.encodedSize ≤ h.vaddr.val+h.filesz.val &&
      h.offset.val+p.addr.val == h.vaddr.val+p.offset.val
    | throw <| IO.userError "ambiguous backing"
  let h := e.phdrs[owner]
  let g : Growth e := ⟨pool,dyn,owner,roundUp (h.offset.val+h.filesz.val) (max 1 p.addralign.val),
    "$ORIGIN/lib".toUTF8.size⟩
  let dy := e.sections[dyn]
  let room := decide (g.cut ≤ g.pos) && e.phdrs.any fun ph =>
    ph.type == PhType.PT_LOAD && ph.offset.val ≤ dy.offset.val &&
      dy.offset.val+dy.encodedSize+16 ≤ ph.offset.val+ph.filesz.val
  let mut free := true
  for i in [pool,dyn] do
    let x := g.rangeAfter i
    free := free && @decide (Growth.outsideTable e.header.shoff.val e.sections.size x)
      (by unfold Growth.outsideTable IntervalDisjoint; infer_instance)
    for j in List.finRange e.sections.size do
      let y := g.rangeAfter j
      if i != j then
        free := free && @decide (Growth.separate x y) (by unfold Growth.separate IntervalDisjoint; infer_instance)
  let mut sections := e.sections.size == f.sections.size
  for i in List.finRange e.sections.size do
    if let some s := f.sections[i.val]? then
      sections := sections && decide (Growth.range s = g.rangeAfter i)
    else sections := false
  let mut programs := e.phdrs.size == f.phdrs.size
  for i in List.finRange e.phdrs.size do
    if let some ph := f.phdrs[i.val]? then
      let old := e.phdrs[i]
      let delta := if i=owner then g.extra else 0
      programs := programs && decide (ph = {old with filesz := ⟨old.filesz.val+delta⟩, memsz := ⟨old.memsz.val+delta⟩})
    else programs := false
  let oldValid := (validateBytes a).isOk
  let s := room && free && oldValid && e.dynamicIdx != some pi && e.interpIdx != some pi
  let bind := sections && programs && e.header.shoff == f.header.shoff && e.interpIdx == f.interpIdx
  IO.println s!"source={s} binding={bind} sections={sections} programs={programs} validate={(validateBytes b).isOk} strict={(parseLoadable b).isOk} outside={repr (firstOutOfLoadSection f)}"
  IO.println s!"pool={pi} dynamic={di} load={owner.val} cut={g.cut} pos={g.pos} poolSize={g.poolSize} growth={g.extra} dynamicSize={dy.encodedSize}->{(f.sections[di]?.map Section.encodedSize).getD 0}"

def main (args : List String) : IO Unit := do
  match args with
  | ["--validate",f] =>
    let bs ← IO.FS.readBinFile f
    IO.println s!"validate={(validateBytes bs).isOk} strict={(parseLoadable bs).isOk}"
  | [s,d] => observe (← IO.FS.readBinFile s) (← IO.FS.readBinFile d)
  | _ => throw <| IO.userError "supply source and result or --validate file"
