import ElfTheory.TableReplacement

open ElfTheory NeededRead TableReplacement NeededPool Coordinates

private def compatible (groups : List Choices) (q : Bytes) :=
  decide (Consistent q) && groups.all fun g => g.any fun a => a.all fun v => q.contains v

private theorem sufficient (h : compatible gs q) : Compatible gs := by
  simp only [compatible,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨consistent,all⟩ := h
  refine ⟨q,consistent,by simp,?_⟩
  intro g member
  obtain ⟨a,belongs,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp all g member)
  exact ⟨a,belongs,fun i m => by simpa using List.all_eq_true.mp ok i m⟩

def main (args : List String) : IO UInt32 := do
  let moved := args.head? == some "--moved"
  let [file,old,newName] := if moved then args.tail else args | return 2
  let src ← IO.FS.readBinFile file
  let op := VersionEdit.change fun s => if s == old.toUTF8 then newName.toUTF8 else s
  let some input := acquire? src op | return 3
  let some p := input.prepare? moved | return 3
  let oldSize := (TableExtent.original p.original).len
  let mut bytes : Bytes := []
  for (r,prior) in p.layout.refs.zip p.original.refs do
    let some original := prior.name src | return 4
    let some oldIndex := Word.readAt src prior.word.pos prior.word.len | return 5
    let want := op r.role original
    let index := if want == original then oldIndex else oldSize
    let some spell := Spelling.requirements r.pool.pos r.pool.len index want | return 6
    bytes := Word.requestAt r.word.pos index r.word.len ++ spell ++ bytes
  unless oldSize+(p.length-oldSize) ≤ p.layout.pool.len &&
      compatible (p.alternatives op) bytes do return 7
  IO.println s!"Compatible source assignment at index {oldSize}, bound {p.length}"
  return 0
