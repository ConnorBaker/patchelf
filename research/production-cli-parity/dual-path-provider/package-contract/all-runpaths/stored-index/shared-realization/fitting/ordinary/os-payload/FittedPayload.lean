import SourceBound
import PayloadOn

open Patchelf Patchelf.Elf Patchelf.CLI ClassView StoredRunpath StoredNeeded RetagPackage
namespace PackageRpath.Payload
open Action CanonicalFitting

def windows (src : ByteArray) (f : Format) (v : View) :=
  headerWindows src f ++ payloadSpans v

structure Original (src : ByteArray) where
  format : Format
  encoding : identify src = .ok format
  v : View
  header : view src = .ok v
  backed : ∀ s ∈ windows src format v, s.pos+s.len ≤ src.size

def original (src : ByteArray) : Except String (Original src) := do
  let ⟨f,hf⟩ ← StoredNeeded.marked (identify src)
  let ⟨v,hv⟩ ← StoredNeeded.marked (view src)
  if h : ∀ s ∈ windows src f v, s.pos+s.len ≤ src.size then return ⟨f,hf,v,hv,h⟩
  throw "program payload or metadata outside the original file"

abbrev Original.reads (o : Original src) := windows src o.format o.v

/-- Any size-preserving construction can keep the ordered OS read by preserving the
    elected original windows. The output's actual reader elects its own program table. -/
theorem Original.retained (o : Original src) {out : ByteArray} (size : out.size=src.size)
    (keep : ∀ s ∈ o.reads, s.bytes out=s.bytes src) : Observed src out := by
  have pass (s) (hs : s ∈ o.reads) := And.intro (o.backed s hs) (keep s hs)
  have hv := sameView src out o.format o.encoding size (fun s mem => pass s (List.mem_append_left _ mem))
  exact payloadsOn o.v o.header (hv.trans o.header) size (fun s mem => pass s (List.mem_append_right _ mem))

theorem Original.fitting (o : Original src) (h : Stored.Effect src w out (o.reads ++ extra)) :
    Observed src out := o.retained h.size fun s mem => h.retained s (List.mem_append_left _ mem)

/-- Under the original-source hypotheses of the joined fitting law, with the elected
    spans in its byte permissions, the very same ordinary writer result passes OS publication. -/
theorem fromSharedSource (o : Original src) (parsed : parse src = .ok pe) (s : Selection)
    (canonical : (select opts src w pe.elf).map Subtype.val = .ok s)
    (r : Rights src [] old linked) (acquired : Action.original src = .ok ⟨(),old,linked,r⟩)
    (owned : Fitting.ownership r w = .ok ()) (one : r.rows.filter Stored.path = [(s.tag.encodeU64.toNat,s.lo)])
    (spelling : (StringTable.mk (r.pool.bytes src)).lookup s.lo = some text) (fit : w.size ≤ text.size)
    (force : opts.forceRpath = true) (pool : s.poolAt = r.pool.pos)
    (limit : s.hi = s.lo+text.size) (room : r.pool.pos+s.lo+text.size < src.size)
    (tags : tagWords r.head r.rows = Fitting.tagPlan s) (tagRoom : s.tagAt+8 ≤ src.size)
    (tagFrame : Licensed src (tagWords r.head r.rows) [⟨r.pool.pos+s.lo,text.size+1⟩])
    (license : Licensed src (Fitting.words r w s.lo text.size) (Fitting.frame r (o.reads ++ extra)))
    (prefixOK : (prefix? src (Fitting.words r w s.lo text.size) (Fitting.frame r (o.reads ++ extra)) r.head (Stored.editRows id r.rows).1).isSome)
    (mappedWindow : Fitting.Windows src r.pool (Fitting.words r w s.lo text.size) w r.rows)
    (linkedWindow : Fitting.Windows src r.head.pool.file (Fitting.words r w s.lo text.size) w r.rows) :
    ∃ out, Fitting.guarded src w (o.reads ++ extra) = .ok out ∧
      replaceMultiplePathsBytes opts src pe.elf w = .ok (.bytes out.val) ∧ Observed src out.val := by
  obtain ⟨out,_,guarded,_,ordinary⟩ := Fitting.fromSharedSource parsed s canonical r acquired owned one
    spelling fit force pool limit room tags tagRoom tagFrame license prefixOK mappedWindow linkedWindow
  exact ⟨out,guarded,ordinary,o.fitting out.property⟩

def apply (opts : Options) (src w : ByteArray) (extra : List Span := []) :
    Except String {p : ParsedElf × ByteArray // parse src = .ok p.1 ∧
      replaceMultiplePathsBytes opts src p.1.elf w = .ok (.bytes p.2) ∧ Observed src p.2} := do
  let o ← original src
  let ⟨⟨pe,out⟩,hp,normal,_⟩ ← Fitting.bound opts src w (o.reads ++ extra)
  return ⟨(pe,out.val),hp,normal,o.fitting out.property⟩

end PackageRpath.Payload
#print axioms PackageRpath.Payload.Original.retained
#print axioms PackageRpath.Payload.fromSharedSource
#print axioms PackageRpath.Payload.apply
