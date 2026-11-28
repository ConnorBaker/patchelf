import ErasureTransport
import IndependentFile
import SectionZero

open Editor Editor.Header Editor.ResolutionNote OccurrenceErase

private def need (ok : Bool) (what : String) : IO Unit := unless ok do throw (IO.userError what)

private def check (src : ByteArray) (split : Bool) (folder : System.FilePath) : IO Unit := do
  let some b := observe? src | throw (IO.userError "original occurrences")
  let some (p,r,_) := b.programs.find? (fun (_,r,_) => r.frame.isSome) | throw (IO.userError "program record")
  let some hit := r.frame | throw (IO.userError "missing frame")
  let some (ws,_) := (erasure (fun _ _ _ => .ok []) src).toOption | throw (IO.userError "incumbent erasure")
  let mid := emit src ws
  let f := format src
  let count : Area := ⟨f.pick 48 60,2⟩
  let size : Area := ⟨p.base+f.rowSize true,f.width⟩
  let raw : Area := ⟨p.file.pos+hit.pos,hit.len⟩
  let some s := SharedRealization.derive? src | throw (IO.userError "shared resource")
  let target (out : ByteArray) := remaining src == some (state out)
  let keep (a : Area) (out : ByteArray) := a.bytes src == a.bytes out
  let misses := (s.plan.claims src).filterMap fun (a,expected) =>
    if a.bytes mid == expected then none else some (a.pos,a.len)
  let head := (0,64)
  need (misses == (if split then [(b.programTable.1.pos,b.programTable.1.len),head] else [head])) "claim mismatch"
  need (target mid == !split && keep raw mid == split && !keep count mid) "incumbent readings"
  need (target s.out && keep raw s.out == split && keep count s.out) "source-derived readings"
  for (area,allowed) in [(count,true),(size,false),(raw,split)] do
    need ((SharedRealization.derive? src [area]).isSome == allowed) "shared physical hold"
    need ((IndependentFile.derive? src [area]).isSome == allowed) "independent physical hold"
  let named := b.named.file
  let positive := (named.bytes src).copySlice 0 s.out named.pos named.len
  need (target positive && keep named positive && keep raw positive) "original positive reader"
  need (!(noteState s.out.size |>.spans s.out).any (·.overlaps named)) "retired bytes read by NOTE"
  let some oldNames := (Section.scope mid).toOption | throw (IO.userError "ordinary directory")
  let some otherNames := (Section.scope s.out).toOption | throw (IO.userError "certified directory")
  let empty (x : ByteArray) := (Section.named? x ByteArray.empty).toOption.map (Option.map Entry.base)
  need (empty src == some none && empty mid == some none && empty s.out == some (some b.named.base)) "empty section-name lookup"
  need ((SectionZero.labels oldNames).length+1 == (SectionZero.labels otherNames).length) "different active row counts"
  for (key,out) in [("ordinary",mid),("shared",s.out),("positive",positive)] do IO.FS.writeBinFile (folder/key) out
  IO.println s!"split={split} nominal={r.bytes.size} residual={r.foreign.size} retained={named.len} misses={misses}"

def main (args : List String) : IO Unit := do
  let [stock,detached,dest] := args | throw (IO.userError "stock redirected output-directory")
  let a ← IO.FS.readBinFile stock
  let b ← IO.FS.readBinFile detached
  need (state a == state b && remaining a == remaining b) "equal original NOTE observations"
  for (src,split,label) in [(a,false,"stock"),(b,true,"split")] do
    let dir := System.FilePath.mk dest / label
    IO.FS.createDirAll dir
    check src split dir
