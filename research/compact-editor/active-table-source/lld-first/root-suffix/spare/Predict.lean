import Cuts
import Slot
import Batteries.Tactic.OpenPrivate

open Editor Editor.Header Editor.Dynamic
open private offer from Cuts
open private Image image Image.pool Image.ps Image.strtab Image.load Image.placementReads
  nameIndex place sourcePages tailPool? from Editor.Dynamic

/-- Predict the row write from the registered original-byte law and its independently
checked permissions. The caller chooses a cut on the actual table. -/
private def predict (b : ByteArray) (index ordinal : Nat) (worlds : Option (List Nat)) :
    Except String {out : ByteArray // ∃ q : SourceCut b, q.xs.length = ordinal ∧ out = q.output (29,index) ∧
      insertPrefix b q.table.2 q.site.table.2 q.site.entry (q.xs++q.ys) [(29,index)] worlds ordinal =
        .ok out} := do
  let some ⟨q,ord⟩ := offer b ordinal | throw "no source cut"
  if fits : index < 256^(format b).width then
    let ⟨(),ok⟩ ← MonadAttach.attach (m := ExceptT String Id) (prefixPermission b q.table.2 q.site.table.2
      q.site.entry (q.xs++q.ys) [(29,index)] (prefixPayload b q.site.entry (q.xs++q.ys) [(29,index)] q.xs.length) worlds q.xs.length)
    let theoremAtCut := (q.insert (29,index) (show (29 : Nat) ≠ 0 by decide)
      (Nat.lt_of_lt_of_le (by decide : 29 < 2^32) (word_bound _)) fits).2.2 worlds ok
    return ⟨q.output (29,index), q, ord.down, rfl, ord.down ▸ theoremAtCut⟩
  throw "index exceeds ELF word"

private def tag (step : Except String α) := match step with | .ok _ => "yes" | .error e => e

def Spare.probe (args : List String) : IO Unit := do
  let [file,request] := args | throw (IO.userError "expected source and path")
  let src ← IO.FS.readBinFile file
  let v ← IO.ofExcept (image src)
  let (index,pool) ← IO.ofExcept ((nameIndex 0 request.toUTF8).run (Image.pool v))
  let worlds := some (sourcePages (Image.ps v) (some ((Image.strtab v),(Image.load v).info)))
  let old ← IO.ofExcept (prefixWords src)
  let fitting := Fit.qualify src request
  IO.println s!"fitting={tag fitting}"
  if let .ok candidate := fitting then IO.FS.writeBinFile (file ++ ".fitting") candidate.val
  if old.any (fun row => row.1 == 15 || row.1 == 29) then return
  IO.println s!"original_head={tag (predict src index 0 worlds)}"
  IO.println s!"original_stop={tag (predict src index (old.length-1) worlds)}"
  let (site,_) ← IO.ofExcept (prefixSite src)
  if (old.length+1)*(2*(format src).width) > site.entry.file.len then return
  let writes ← IO.ofExcept (place v src pool none)
  let (memory,spans) ← IO.ofExcept (Image.placementReads v src)
  for l in (Image.ps v) do
    for stay in [true,false] do
      if l.base != (Image.load v).base && stay then continue
      let candidate := (tailPool? v src pool memory.ranges spans l stay).filter (preserves src spans)
      if candidate == some writes then IO.println s!"pool_tail={l.base},{stay}"
  let staged := emit src writes
  IO.println s!"staged_head={tag (predict staged index 0 worlds)}"
  IO.println s!"staged_stop={tag (predict staged index (old.length-1) worlds)}"
  if let .ok ⟨out,_⟩ := predict staged index 0 worlds then IO.FS.writeBinFile (file ++ ".predicted") out
