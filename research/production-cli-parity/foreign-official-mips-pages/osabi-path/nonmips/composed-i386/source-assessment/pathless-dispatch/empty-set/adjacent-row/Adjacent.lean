module
public import Patchelf.Elf.ClassPathSlot
@[expose] public section
open Patchelf Elf ClassView StoredNeeded
namespace I386Adjacent

/-- On the selected source, these three size words may change together and all
    enrolled physical reads keep their old bytes. -/
structure Claim (src : ByteArray) where
  words : Words
  reads : List Span
  held : Licensed src words reads

def Claim.bytes (p : Claim src) := emit src p.words

theorem Claim.fields (p : Claim src) : (∀ w ∈ p.words, w.1.bytes p.bytes=w.2) ∧
    (∀ r ∈ p.reads, r.bytes p.bytes=r.bytes src) :=
  ⟨fun _ h => emit_word p.held h, fun _ h => emit_read p.held h⟩

def acquire (src : ByteArray) : Except String (Claim src) := do
  let v ← view src
  let some layers := v.i386Pages src | throw "expected i386 page roles"
  let dyn ← v.section src ".dynamic"
  let f := v.format
  let si ← uniqueIndex v.sections (·.kind == 6) "ambiguous linked DYNAMIC"
  let pi ← uniqueIndex v.segments (·.kind == 2) "ambiguous program DYNAMIC"
  let s := f.field src f.sectionTable (v.shBase si)
  let p := f.field src f.program (v.phBase pi)
  let stride := f.dynamic.size
  let rows ← f.rows src dyn.file
  need (v.sections[si]? == some dyn && stride == 8 && dyn.file.len == (rows.size+1)*stride &&
    !rows.any (pathTag ·.1) && s .entrySize == stride &&
    p .offset == dyn.file.pos && p .address == dyn.addr &&
    p .fileSize == dyn.file.len && p .memorySize == dyn.file.len) "expected one shared final null"
  let tail : Span := ⟨dyn.file.pos+dyn.file.len,stride⟩
  let wide : Span := ⟨dyn.file.pos,dyn.file.len+stride⟩
  let memory : Span := ⟨dyn.addr+dyn.file.len,stride⟩
  need (s .alignment == 4 && tail.pos%4 == 0 && memory.pos%4 == 0 &&
    v.pht.within src.size && v.sht.within src.size && !v.pht.overlaps v.sht &&
    !v.ehdr.overlaps v.sht && !v.ehdr.overlaps v.pht &&
    ![v.ehdr,v.pht,v.sht].any (wide.overlaps ·) && wide.within src.size &&
    tail.bytes src == ⟨Array.replicate stride 0⟩) "unavailable adjacent zero row"
  need (!v.sections.any (fun sec =>
    (sec.kind != 8 && tail.overlaps sec.file) ||
    (sec.addr != 0 && memory.overlaps ⟨sec.addr,sec.file.len⟩)) &&
    !v.segments.any (fun seg => seg.kind != 1 && tail.overlaps seg.file)) "adjacent row has another owner"
  need ((← v.backing src dyn.addr wide.len) == wide &&
    (← v.runtimeOrigin (some layers) src dyn.addr wide.len) == wide &&
    (← v.i386ProgramRoles src layers) == [v.pht.pos,v.pht.pos]) "adjacent row lacks common backing"
  let cells := [f.program.locate .fileSize (v.phBase pi),f.program.locate .memorySize (v.phBase pi),
    f.sectionTable.locate .fileSize (v.shBase si)]
  need (cells.all (fun c => c.len == 4 && c.within src.size && wide.len < 2^32))
    "unrepresentable extent"
  let objects ← objectLocations v src
  let objectReads := objects.filterMap (·.file) ++ (← mappedObjectReads layers src.size
    (objects.map (·.memory)) (tail::cells))
  need (!objectReads.any (tail.overlaps ·)) "adjacent row contains an object"
  let payload := (v.sections.toList.filter (·.kind != 8)).map (·.file) ++
    (v.segments.toList.filter fun seg => seg.kind != 1 && !(seg.kind == 6 && seg.file == v.pht)).map (·.file)
  let words := cells.map fun c => (c,encode f c.len wide.len)
  let watchers := v.segments.zipIdx.toList.filterMap fun (seg,j) =>
    let r := f.field src f.program (v.phBase j)
    if seg.kind == 1 || seg.kind == 2 || (seg.kind == 6 && seg.file == v.pht) then none
    else some (Span.mk (r .address) (r .memorySize))
  let mapped ← mappedObjectReads layers src.size watchers cells
  let reads := v.ehdr :: tail :: (outsideFields v.pht cells ++ outsideFields v.sht cells ++
    payload ++ objectReads ++ mapped)
  if h : Licensed src words reads then return ⟨words,reads,h⟩
  throw "size fields conflict with retained bytes"

/-- Original success always has priority. On an ineligible expansion preserve its refusal. -/
def attempt (src : ByteArray) (enabled : Bool) (set : ByteArray → Except String ByteArray) : Except String ByteArray :=
  match set src with
  | .ok out => .ok out
  | .error prior => do
    unless enabled do throw prior
    let .ok p := acquire src | throw prior
    set p.bytes

theorem existing {set : ByteArray → Except String ByteArray} (ok : set src = Except.ok out) :
    attempt src enabled set = .ok out := by simp [attempt,ok]

end I386Adjacent
