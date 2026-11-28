import ElfTheory.FirstPathPublication
import ElfTheory.Interpreter
import ElfPairExtent
open Editor.Header ElfTheory


private def coordinates (programs : Array Entry) :=
  programs.toList.map fun e => (e.base,e.kind)

/-- Every source-qualified ordinary singleton winner promises these original coordinates. -/
theorem original_directory_coordinates (p : FirstPath.Plan src name) (published : p.Published) :
    ∃ f : Removal.Original p.output true, Removal.original? p.output true = some f ∧
      coordinates f.root.programs = coordinates p.original.root.programs := by
  obtain ⟨f, h⟩ := published
  refine ⟨f, f.selected, ?_⟩
  rw [h.1]
  let s := p.loc
  change coordinates s.programs = coordinates p.original.root.programs
  unfold coordinates ExtendedLoad.Offer.programs
  have eq := congrArg (fun xs : Array Entry => xs.toList.map (fun e => (e.base,e.kind))) s.split
  apply Eq.trans _ eq.symm
  change (s.pre ++ s.row :: s.post).toArray.toList.map _ =
    (s.pre ++ s.old :: s.post).toArray.toList.map _
  simp only [List.map_append, List.map_cons]
  rfl

private def read? (src : ByteArray) := do
  let o ← Removal.original? src true
  return (ElfTheory.Interpreter.readFile src.data.toVector, ← Removal.roleNames 29 o.tables o.rows,
    ← ((FirstPath.labelDirectory src.size).run.run src).toOption)

/-- Two distinguishable outputs of independent file readers. -/
private def contrast (fixed reordered changed : ByteArray) : Bool := Id.run do
  let some o := Removal.original? fixed true | return false
  let some baseline := read? fixed | return false
  for (b, samePrograms, sameNote) in [(reordered,false,true),(changed,true,false)] do
    let some fresh := Removal.original? b true | return false
    unless read? b == some baseline && o.root.sections == fresh.root.sections &&
        (o.root.programs == fresh.root.programs) == samePrograms &&
        (Editor.ResolutionNote.state fixed == Editor.ResolutionNote.state b) == sameNote do return false
  return true

def main (files : List String) : IO Unit := do
  let [src, pair, extra, named, fixed, reordered, changed, originalNext, pairNext, namedNext] ← files.mapM (fun (file : String) => IO.FS.readBinFile file)
    | throw (IO.userError "expected ten files")
  unless contrast fixed reordered changed do throw (IO.userError "directory/NOTE controls differ")
  let path := "/foo:/bar:/xxxxxxxxxxxxxxx".toUTF8
  let interp := "/lib/ld-linux-aarch64.so.1".toUTF8
  let some b := ElfPairExtent.build? src path interp | throw (IO.userError "source refused")
  unless pair == emit src b.writes do throw (IO.userError "public and pure pair differ")
  let before := Editor.ResolutionNote.state src
  unless before.2.map (·.1.map ByteArray.size) == some [16,32,36] do throw (IO.userError "source section notes")
  for (out,same,n) in [(pair,false,27),(extra,true,16),(named,true,16)] do
    let some f := Removal.original? out true | throw (IO.userError "fresh directory")
    let elected ← IO.ofExcept (Editor.Section.site out ".interp".toUTF8)
    let now := Editor.ResolutionNote.state out
    unless elected.entry.file.bytes out == interp.push 0 && ElfTheory.Interpreter.readFile out.data.toVector == some interp.data.toList &&
        Removal.roleNames 29 f.tables f.rows == some [[path],[path],[path]] &&
        before.1 == now.1 && before.2.map Prod.snd == now.2.map Prod.snd &&
        now.2.map (·.1.map ByteArray.size) == some [n,32,36] && (before == now) == same &&
        b.held.all (fun a => a.bytes src == a.bytes out) do throw (IO.userError "file observation")
    IO.println s!"{out.size} bytes, fresh section NOTE extents {[n,32,36]}, complete NOTE agreement {same}"
  for (out,agree,extents) in [(originalNext,true,[16,32,36]),(pairNext,false,[32,36,27]),(namedNext,true,[16,32,36])] do
    let fresh := Editor.ResolutionNote.state out
    unless (before == fresh) == agree && fresh.2.map (·.1.map ByteArray.size) == some extents do
      throw (IO.userError "successor NOTE readings")
    IO.println s!"after dependency rename: fresh section extents {extents}, complete NOTE agreement {agree}"
