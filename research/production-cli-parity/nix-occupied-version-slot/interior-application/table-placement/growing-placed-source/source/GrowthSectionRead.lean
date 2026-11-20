import VersionPoolLicense
import GrowthLinked
open Patchelf.Elf ClassView StoredNeeded VersionSupport
namespace FixedOrigin.Version

attribute [local irreducible] VersionSupport.wordDemand versions Schema.locate Format.read Span.bytes

local instance : DecidableEq Span := fun ⟨p,n⟩ ⟨q,m⟩ =>
  if h : p=q ∧ n=m then isTrue (by rcases h with ⟨rfl,rfl⟩; rfl) else isFalse (by rintro e; exact h ⟨congrArg Span.pos e, congrArg Span.len e⟩)

private def present : (x : Option α) → Except String {v // x = some v}
  | none => throw "missing linked VERNEED pool"
  | some x => return ⟨x,rfl⟩

private theorem decode_eq (r : NeedRoot) (f : Format) (src poolBytes : ByteArray) (pool area : Span)
    (k count : Nat) (link : r.linked = some (k,pool))
    (loc : r.area = area) (c : r.count = count)
    (valid : (area.within src.size && k == 3 && pool.within src.size) = true)
    (fits : count ≤ area.len/16) (poolRead : pool.bytes src = poolBytes)
    (seen : (versions f area area.pos count).run src = .ok (ws,trace)) :
    decodeRoot f src r = ws.mapM (wordDemand f area ⟨poolBytes⟩ src) := by
  simp only [decodeRoot,link,loc,c,valid,poolRead,seen]
  simp [fits,need,pure,Except.pure,bind,Except.bind]

private def root (license : LinkedNameSource dst) (src : ByteArray) (q : Output dst) (f : Format) (a b : NeedRoot) :
    Except String (PLift (decodeRoot f dst b = decodeRoot f src a)) := do
  let ⟨geometry⟩ ← ensure (b.area = a.area ∧ b.count = a.count) "moved version records or count"
  let ⟨(left,old),before⟩ ← present a.linked
  let ⟨(right,new),after⟩ ← present b.linked
  let ⟨source⟩ ← ensure ((a.area.within src.size && left == 3 && old.within src.size)=true) "invalid source version span or pool"
  let ⟨target⟩ ← ensure ((a.area.within q.size && right == 3 && new.within q.size)=true) "invalid planned version span or pool"
  let ⟨pool,found,pref⟩ ← license (old.bytes src) new
  let ⟨(ws,trace),seen⟩ ← marked ((versions f a.area a.area.pos a.count).run src)
  let ⟨bytes⟩ ← allFacts (P := fun s : Span => s.bytes dst = s.bytes src) (fun s => do
    let ⟨v,read⟩ ← q.window s
    let ⟨same⟩ ← ensure (v = s.bytes src) "changed linked version chain"
    return ⟨read.trans same⟩) trace
  let ⟨kept⟩ ← allFacts (P := fun w => wordDemand f a.area ⟨pool⟩ dst w = wordDemand f a.area ⟨old.bytes src⟩ src w) (fun w => word src q f a.area w ⟨old.bytes src⟩ ⟨pool⟩ pref) ws
  have fresh := (versions f a.area a.area.pos a.count).replay seen bytes
  have eq := mappedEq (f := wordDemand f a.area ⟨pool⟩ dst) (g := wordDemand f a.area ⟨old.bytes src⟩ src) ws kept
  let ⟨count⟩ ← ensure (a.count ≤ a.area.len/16) "VERNEED count exceeds extent"
  have leftRead := decode_eq a f src (old.bytes src) old a.area left a.count before rfl rfl source count rfl seen
  have rightRead := decode_eq b f dst pool new a.area right a.count after geometry.1 geometry.2
    (by simpa only [q.bound] using target) count found fresh
  return ⟨rightRead.trans (eq.trans leftRead.symm)⟩


private def pairs (f g : α → Except String β)
    (step : (a b : α) → Except String (PLift (g b = f a))) : (xs ys : List α) →
    Except String (PLift (ys.mapM g = xs.mapM f)) 
  | [],[] => return ⟨rfl⟩
  | a::xs,b::ys => do
    let ⟨head⟩ ← step a b
    let ⟨tail⟩ ← pairs f g step xs ys
    return ⟨by simp only [List.mapM_cons,head,tail]⟩
  | _,_ => throw "different number of VERNEED sections"

def linked (license : LinkedNameSource dst) (src : ByteArray) (q : Output dst) (v w : View) (fmt : w.format = v.format) :
    Except String {d // PathVersionNeeds.sections src v = .ok d ∧ PathVersionNeeds.sections dst w = .ok d} := do
  let ⟨ys,planned⟩ ← q.rows w w.sections.zipIdx.toList
  let xs := roots v (countAt v src)
  let ⟨eq⟩ ← pairs (decodeRoot v.format src) (decodeRoot v.format dst) (root license src q v.format) xs ys
  let ⟨d,old⟩ ← marked (PathVersionNeeds.sections src v)
  return ⟨d,old,by rw [sections_roots,fmt,show roots w (countAt w dst) = ys from planned,eq]; exact (sections_roots v src).symm.trans old⟩
end FixedOrigin.Version
#print axioms FixedOrigin.Version.linked
