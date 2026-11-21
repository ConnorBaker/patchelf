import PayloadPair
open Patchelf Elf CLI ClassView StoredNeeded I386Insertion I386Image
namespace I386Object
/-- Use the file coordinate actually selected by the projected symbol and owner. -/
private def disk (p : Model) (g : p.Frame) (q : Span) :
    Except String {b // q.bytes p.out = b} := do
  let k := oldAt p.cut p.advance q.pos
  let s := Span.mk k q.len
  let ⟨ok⟩ ← demand (physical p.cut p.advance k=q.pos ∧ k+q.len≤p.src.size ∧ Window p.cut p.advance p.move s)
    "object file slice crosses an unsupported placement"
  return ⟨ModeVersions.assignedWindow p.src p.ws s ok.2.1,by
    have h := projected p.src p.ws g.install s ok.2.1 ok.2.2
    cases q; simpa only [s,ok.1] using h⟩

private def one (p : Model) (g : p.Frame) (w : Geometry p) (o : ObjectLocation) :
    Except String {u : ObjectValue // (do
      return (o.table,o.symbol,o.file.map (·.bytes p.out),← objectPayload p.v p.out w.pages o.memory)) =
      Except.ok u} := do
  let ⟨file,fh⟩ ← (match h : o.file with
    | none => pure ⟨none,by simp⟩
    | some q => do let ⟨b,hb⟩ ← disk p g q; return ⟨some b,by simp [hb]⟩ :
    Except String {b // o.file.map (·.bytes p.out) = b})
  if z : shortZero w.pages o.memory then
    return ⟨(o.table,o.symbol,file,o.memory.len,none),by simp [shortcut,z,fh,bind,Except.bind,pure,Except.pure]⟩
  else
    let ⟨b,hb⟩ ← p.mappedBytes g w o.memory.pos o.memory.len
    return ⟨(o.table,o.symbol,file,o.memory.len,if b.data.all (· == 0) then none else some b),by simp [shortcut,z,fh,hb,bind,Except.bind,pure,Except.pure]⟩

private def projectedValues (p : Model) (g : p.Frame) (w : Geometry p) (xs : List ObjectLocation) :
    Except String {vs // objectValues p.v p.out w.pages xs=.ok vs} := do
  match xs with
  | [] => return ⟨[],rfl⟩
  | x::xs =>
    let ⟨a,ha⟩ ← one p g w x
    let ⟨b,hb⟩ ← projectedValues p g w xs
    return ⟨a::b,by
      unfold objectValues at hb ⊢
      rw [List.mapM_cons,ha,hb]; rfl⟩

def forecast (p : Model) (g : p.Frame) (w : Geometry p) :
    Except String {v : Except String (List ObjectValue) // i386PathObjects p.out=v} := do
  let ⟨atLoc⟩ ← locations p g
  match plan : ModelLocations p with
  | .error why => return ⟨.error why,by
      simp [i386PathObjects,w.parsed,w.mapped,atLoc,plan,bind,Except.bind]⟩
  | .ok xs =>
    let ⟨vs,projected⟩ ← projectedValues p g w xs
    return ⟨.ok vs,by
      simp [i386PathObjects,w.parsed,w.mapped,atLoc,plan,projected,bind,Except.bind]⟩

def selected (orig : ByteArray) (p : Model) (g : p.Frame) (w : Geometry p) :
    Except String {vs // i386PathObjects orig=.ok vs ∧ i386PathObjects p.out=.ok vs} := do
  let ⟨before,old⟩ ← getRead (i386PathObjects orig)
  let ⟨result,after⟩ ← forecast p g w
  let ⟨vs,read⟩ ← getRead result
  let ⟨eq⟩ ← demand (before=vs) "selected symbol file or mapped object payload changed"
  return ⟨vs,eq ▸ old,after.trans read⟩
end I386Object
