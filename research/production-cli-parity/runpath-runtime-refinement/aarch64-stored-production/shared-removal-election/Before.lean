import Patchelf.Elf.StoredRunpathStop
namespace Patchelf.Elf.ClassView.StoredRunpath.Before
open StoredNeeded

def removalPlan (src : ByteArray) : Except String (RemovalPlan src) := do
  match reading : read src with
  | .error e => throw e
  | .ok (r,ss) =>
    match assigned : DynamicRows.assignments src r.head.v.format ⟨r.head.dyn.file,r.rows.toArray⟩ with
    | .error e => throw e
    | .ok ws =>
      if licensed : Licensed src ws (r.removalFrame ss) then
        let some scan := prefix? src ws (r.removalFrame ss) r.head (r.rows.filter DynamicRows.retained)
          | throw "source copies do not license stable path removal"
        return ⟨r,ss,reading,ws,assigned,licensed,scan.down⟩
      else throw "path removal conflicts with an elected source read"

def remove (src : ByteArray) : Except String ByteArray := do
  let plan ← removalPlan src
  return plan.output

def checkStop (src : ByteArray) (r : Read) (ss : List Span) (reading : read src = .ok (r,ss))
    (copyResidual : Bool) : Except String (StopPlan src) := do
  let ws := r.stopWords src copyResidual
  let frame := r.stopFrame ss
  if licensed : Licensed src ws frame then
    let some scan := prefix? src ws frame r.head (r.rows.filter DynamicRows.retained)
      | throw "source prefix requires a different path removal"
    return ⟨r,ss,reading,copyResidual,licensed,scan.down⟩
  else throw "terminator choice conflicts with an elected source read"

def stopPlan (src : ByteArray) : Except String (StopPlan src) := do
  match reading : read src with
  | .error e => throw e
  | .ok (r,ss) =>
    match checkStop src r ss reading true with
    | .ok p => return p
    | .error _ => checkStop src r ss reading false

def removeStop (src : ByteArray) : Except String ByteArray := do
  let (r,_) ← read src
  if r.rows.all DynamicRows.retained then return src
  let p ← stopPlan src
  return p.output

def removePreferred (src : ByteArray) : Except String ByteArray :=
  match removeStop src with
  | .ok out => .ok out
  | .error _ => remove src

end Patchelf.Elf.ClassView.StoredRunpath.Before
