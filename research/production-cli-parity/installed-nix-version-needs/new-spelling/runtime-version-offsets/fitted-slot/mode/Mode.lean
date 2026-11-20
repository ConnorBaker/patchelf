import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView
namespace OriginalMode
open StoredNeeded MappedPathSet

/-- Elect one field for this role. Only this role's field is removed from its original frame. -/
def tagField (src : ByteArray) (v : View) (role : PathNameRole) (linked : Bool) :
    Except String (Span × List Span) := do
  let #[(row,i)] := role.rows.zipIdx.filter (fun (row,_) => pathTag row.1)
    | throw "requires one original path per role"
  let extent ← if linked then pure role.extent else
    v.runtimeOrigin (some role.layers) src role.extent.pos role.extent.len
  let cell := v.format.dynamic.locate .tag (extent.pos+i*v.format.dynamic.size)
  need (cell.within src.size && v.format.read src cell.pos cell.len == row.1)
    "selected tag does not have its declared original encoding"
  return (cell,outsideFields extent [cell])

/-- Obtain original support for the pool and tag assignments. No proposed output is read. -/
def assignments (src text : ByteArray) (tag : Nat) (includeObjects : Bool) :
    Except String (Words × List Span) := do
  let some s ← pathNameSource src | throw "requires an original path source"
  let v := s.view
  let (r,area)::_ ← pools src s | throw "no elected pool"
  let #[(_,index)] := r.rows.filter (fun row => pathTag row.1) | throw "multiple paths"
  let some old := (Patchelf.Elf.StringTable.mk r.pool).lookup index | throw "no original path"
  let slot ← versionSlot src area index old text
  need (text.size ≤ slot.stop) "does not fit"
  let mut frames := slot.reads ++ (← prepare src s tag false).reads ++ (← versionResources src s)
  let mut cells := []
  for role in s.linked do
    let (cell,frame) ← tagField src v role true
    cells := cell::cells
    frames := frame ++ frames
  for (_,roles) in s.worlds do
    for role in roles do
      let (cell,frame) ← tagField src v role false
      cells := cell::cells
      frames := frame ++ frames
      for (addr,len,operands) in ← v.observeRelocationRows src (some role.layers) role.rows
          (fun _ addr t sites => (addr,t.records.size,sites)) do
        if len != 0 then frames := (← v.runtimeOrigin (some role.layers) src addr len)::frames
        frames := (operands.flatten.toList.filterMap id).map (fun pos => ⟨pos,1⟩) ++ frames
  let fields := cells.eraseDups
  let support := slot.span::fields
  frames := outsideFields area [slot.span] ++ frames
  if includeObjects then frames := (← objectProtectionAt src s (.ok support)) ++ frames
  let words := (slot.span,slot.bytes)::fields.map fun cell => (cell,encode v.format cell.len tag)
  return (words,frames.filter (fun r => support.any (·.overlaps r)) |>.eraseDups)

def produce (src text : ByteArray) (tag : Nat) (objects : Bool) : Except String ByteArray := do
  let (words,reads) ← assignments src text tag objects
  DynamicRows.write src words reads

theorem fromSource (plan : assignments src text tag objects = .ok (words,reads))
    (license : Licensed src words reads) :
    produce src text tag objects = .ok (emit src words) ∧
    (∀ p ∈ words, p.1.bytes (emit src words) = p.2) ∧
    (∀ r ∈ reads, r.bytes (emit src words) = r.bytes src) := by
  refine ⟨by simp [produce,plan,DynamicRows.write_useful license,Bind.bind,Except.bind],?_,?_⟩
  · rintro ⟨s,b⟩ member
    exact emit_word license member
  · exact fun _ member => emit_read license member
end OriginalMode

def main (args : List String) : IO Unit := do
  let outDir::files := args | throw (IO.userError "directory, source files")
  for path in files do
    let src ← IO.FS.readBinFile path
    for code in [15,29] do
      for useObjects in [true,false] do
        let text := "$ORIGIN/providers".toUTF8
        let result := OriginalMode.produce src text code useObjects
        let resultText ← match result with
        | .error why => pure why
        | .ok out => do
          let name := (System.FilePath.mk path).fileName.getD "unknown"
          IO.FS.writeBinFile (System.FilePath.mk outDir / s!"{name}-{code}-{useObjects}.so") out
          let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no roles")
          pure <| match Patchelf.CLI.PathOccurrences.check src s text (code==15) out with
            | .ok _ => "written; checked" | .error why => "written; "++why
        IO.println (repr (path,code,useObjects,resultText))
