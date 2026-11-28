import ElfTheory.CachedReplacement

open ElfTheory Removal Editor Editor.Header
/-- Construct a witness from the original file. The command is never invoked here. -/
def fromFile (src : ByteArray) (rule : Filter) : Option (PLift (FilterSource src rule)) := do
  let ⟨o,original⟩ ← (original? src).attach
  if votes : DynamicRows.accepts o.rows (rule.vote o.tables) then
    let p := o.filterImage rule
    let ⟨extra,held⟩ ← (o.support? p.after p.bytes).attach
    if bytes : licensed o p.bytes extra then return ⟨o,original,votes,extra,held,bytes⟩
    else none
  else none

open CachedReplacement

private theorem ok {x : Except String α} (h : x.toOption = some y) : x = .ok y := by cases x <;> simp_all [Except.toOption]

private def change (o : Original src) : Filter → Bool
  | .needed ns => o.lines.any (·.any ns.contains)
  | .paths => true

private def cachedFromFile (src : ByteArray) (rule : Filter) : Option Unit := do
  let o ← original? src
  let ⟨v,inspected⟩ ← (ResolutionNote.elected src).toOption.attach
  let some (some desc) := v.named | none
  let ⟨(erase,_),erased⟩ ← (CacheEdit.residualErase? src).attach
  let mid := emit src erase
  let f ← original? mid
  let ⟨target,note⟩ : {x : ResolutionNote.NoteState // OccurrenceErase.remaining src = some x} ← (OccurrenceErase.remaining src).attach
  let ⟨ns,roots⟩ ← (roles src).attach
  let ⟨other,extra⟩ ← (subscribers src).attach
  let ⟨capacity⟩ ← fromFile mid rule
  let ws := [(f.root.named.file.pos,(f.filterImage rule).bytes)]
  let ⟨areas,sites⟩ ← (subscribers? src o.root o.rows (CacheEdit.targets (erase ++ ws))).attach
  let trace := (ResolutionNote.noteState mid.size).spans mid
  if shape : v = ⟨some (some desc),v.runtime⟩ ∧ change o rule then
    if links : o.rows = f.rows ∧ o.tables = f.tables ∧ o.lines = f.lines ∧ o.root.named.file = f.root.named.file ∧
        o.root.runtime.va = f.root.runtime.va ∧ LoadMapping.agrees o.root.programs f.root.programs then
      if scope : roles mid = some ns ∧ subscribers mid = some other then
        if contribution : target = ResolutionNote.state (View.schedule src erase) then
          if perms : ((∀ a ∈ trace, a.stop ≤ mid.size) ∧ preserves mid trace ws) ∧
              (∀ a ∈ areas, a.stop ≤ src.size) ∧ preserves src areas (erase ++ ws) then
            let ⟨rows,tables,lines,named,runtime,mapping⟩ := links
            have _ := remove_from o rule ((ok inspected).trans (congrArg Except.ok shape.1))
                (by cases rule with | paths => trivial | needed _ => exact shape.2) erase erased
                (note.trans (congrArg some contribution)) f rows tables lines named runtime mapping
                roots scope.1 extra scope.2 capacity ws rfl perms.1 sites perms.2.1 perms.2.2
            return ()
          else none
        else none
      else none
    else none
  else none

def main : List String → IO UInt32
  | "--cached" :: file :: words => do
    let rule := if words.isEmpty then Filter.paths else Filter.needed (words.map String.toUTF8)
    return if (cachedFromFile (← IO.FS.readBinFile file) rule).isSome then 0 else 1
  | file :: words => do
    let src ← IO.FS.readBinFile file
    let some law := fromFile src (.needed (words.map String.toUTF8)) | return 1
    have _ := FilterSource.realizes law.down
    return 0
  | _ => return 2
