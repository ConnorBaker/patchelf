import ObjectInterpreter
import TargetSupport
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image PoolIndex
namespace Moved

def runtime (b : SourceReads.File) (source : PathNameSource) (role : PathNameRole) :
    Except String (List ObjectLocation) := do
  let v := source.view
  let f := v.format
  let count := role.symbols.foldl (fun n names => max n names.size) 0
  if count == 0 then return []
  let addr ← dynamicValue role.rows 6 "ambiguous object symbols" "missing object symbols"
  let bytes ← SourceReads.bytes b v role.layers addr (count*f.symbol.size)
  let mut objects := []
  for j in [:count] do
    let sym := f.field bytes f.symbol (j*f.symbol.size)
    let len := sym .fileSize
    let index := sym .link
    if sym .info % 16 != 1 || len == 0 || index == 0 || index ≥ 0xff00 then continue
    let addr := sym .value
    need (addr+len ≤ 256^f.word) "runtime object extent overflow"
    objects := ⟨0,j,none,⟨addr,len⟩⟩::objects
  return objects

def protection (b : SourceReads.File) (source : PathNameSource) (areas : Except String (List Span)) : Except String (List Span) := do
  let objects ← FixedOrigin.Objects.acquire b.size (b.field source.view.format) source
  let mut reads := objects.filterMap (·.file)
  let areas ← areas
  for (_,roles) in source.worlds do
    for role in roles do
      let actual ← runtime b source role
      reads := actual.filterMap (·.file) ++
        (← mappedObjectReads role.layers b.size ((objects ++ actual).map (·.memory)) areas) ++ reads
  return reads

theorem protection_actual : protection (SourceReads.actual src) t areas = objectProtectionAt src t areas := rfl

/-- Exactly the reached cleanup’s declared and mapped physical supports, in traversal order. -/
def objects {s : Start src raw force} (q : Second s) (target : PathNameSource)
    (wire : s.plan.area.bytes (image (Staged.combined q) src) = copied s.plan raw)
    (areas : List Span) : E {reads // objectProtectionAt q.result target (pure areas)=.ok reads} := do
  let p := Staged.combined q
  let b := Staged.file src p.words s.plan.area (copied s.plan raw)
  let ⟨reads,ok⟩ ← getRead (protection b target (pure areas))
  return ⟨reads,by
    rw [Staged.result_combined q]
    have stream : b = SourceReads.actual (image (Staged.combined q) src) := Staged.file_eq wire
    simpa only [stream,protection_actual] using ok⟩

end Moved
