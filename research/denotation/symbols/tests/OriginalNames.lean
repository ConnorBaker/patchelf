import FreshSpellings
import ElfTheory.Removal

namespace ElfTheory.FreshSpellings
open Editor Editor.Header
structure Site where
  word : Area
  symbol : Bool
  index : Nat
  old : ByteArray

/-- One original pool for all readers. Each declared nonempty symbol row is a
    request site. Other dynamic strings and version owners carry identity requests. -/
def original? (src : ByteArray) : Option (List Site) := do
  let o ← Removal.original? src
  let g := o.root
  let l ← VersionOwners.Runtime.route src
  guard (g.strings == l.pool && g.linked == l.pool && l.dynamicPool == l.pool &&
    (Word.readAt src 62 2 != some g.named.info) && l.refs.all (·.pool == l.pool))
  let _ ← ((PoolUses.query src.size l).run src).toOption
  let mut fields : Array (Area × Bool) := #[]
  for ((tag,_),i) in o.rows.zipIdx do
    if [1,14,15,29,0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff].contains tag then
      fields := fields.push (⟨g.named.file.pos + (2*i+1)*g.f.width,g.f.width⟩,false)
  for s in g.sections do
    if s.kind == 0x6ffffffd || s.kind == 0x6ffffffe then guard (s.info == g.named.info)
    if s.info != g.named.info then continue
    if s.kind == 2 then failure -- a distinct static reader can share the same spelling
    if s.kind == 11 then
      for i in [:s.file.len/24] do fields := fields.push (⟨s.file.pos+i*24,4⟩,true)
    if s.kind == 0x6ffffffd || s.kind == 0x6ffffffe then
      let n ← Word.readAt src (s.base+44) 4
      let vs ← (Versions.words src s.file.pos s.file.len n (s.kind == 0x6ffffffd)).toOption
      for (_,p,_) in vs do fields := fields.push (⟨p,4⟩,false)
  guard (l.refs.all fun r => fields.any (·.1 == r.word))
  let table := l.pool.bytes src
  guard (table[0]? == some 0)
  fields.toList.mapM fun (word,symbol) => do
    let index ← Word.readAt src word.pos word.len
    let old ← Indirect.spelling table index
    return ⟨word,symbol,index,old⟩

def Site.request (s : Site) (rename : ByteArray → ByteArray) : Option Name :=
  if s.symbol && s.index == 0 then some none else
    let n := if s.symbol then rename s.old else s.old
    if h : 0 ∉ n.data then some (some ⟨n,h⟩) else none

/-- Serialize indexes at the field widths that elected the input names. -/
def assignments (f : Format) (sites : List Site) (indices : List Nat) :=
  (sites.zip indices).map fun (s,i) => (s.word.pos, f.encode i s.word.len)

def supply? (src : ByteArray) (rename : ByteArray → ByteArray) (capacity : Nat) : Option (ByteArray × Writes) := do
  let sites ← original? src
  let ns ← sites.mapM (fun s => Site.request s rename)
  guard (width ns ≤ capacity && sites.all fun s => width ns ≤ 256^s.word.len)
  let p := pack ns
  return (p.bytes,assignments (format src) sites p.indices)

theorem from_source {src sites ns rename capacity}
    (roster : original? src = some sites) (wanted : sites.mapM (fun s => Site.request s rename) = some ns)
    (room : width ns ≤ capacity) (fit : ∀ s ∈ sites, width ns ≤ 256^s.word.len) :
    let p := pack ns
    supply? src rename capacity = some (p.bytes,assignments (format src) sites p.indices) ∧
    p.bytes.size ≤ capacity ∧ (∀ i ∈ p.indices, ∀ s ∈ sites, i < 256^s.word.len) ∧
    p.indices.mapM (Indirect.symbolName p.bytes) = some (ns.map (Option.map Subtype.val)) := by
  dsimp only
  refine ⟨by simp [supply?,roster,wanted,room,List.all_eq_true,guard]; rw [ite_eq_left fit]; rfl,(pack ns).size ▸ room,?_,(pack ns).reads⟩
  exact fun i hi s hs => Nat.lt_of_lt_of_le ((pack ns).bounds i hi) ((pack ns).size ▸ fit s hs)

end ElfTheory.FreshSpellings
