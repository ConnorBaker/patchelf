import ScalarRole
import FixedMeaning
open Patchelf Elf ClassView StoredNeeded MappedPathSet
namespace StoredMeaning
abbrev E := Except String

private def rights (src : ByteArray) (ws : Words) (reads : List Span) :=
  OrdinaryNames.demand (Licensed src ws reads) "a referenced field or first-NUL spelling changes"
private def fit (src : ByteArray) (s : Span) :=
  OrdinaryNames.demand (s.pos+s.len≤src.size) "origin outside file"

def groupAt (src : ByteArray) (ws : Words) (f : Format) (tab pool : Span) :
    E {ns // StoredRunpath.names f (tab.bytes (emit src ws)) (pool.bytes (emit src ws))=.ok ns} := do
  let ⟨ns,old⟩ ← marked (StoredRunpath.names f (tab.bytes src) (pool.bytes src))
  let ⟨a⟩ ← fit src tab
  let ⟨b⟩ ← fit src pool
  let ⟨r⟩ ← rights src ws (symReads src f tab pool)
  return ⟨ns,group_emit old a b r⟩

def planned (rs : Array (Nat × Nat)) (i : Nat) := rs.map fun (tag,k) =>
  if tag=29 then (29,i) else (tag,k)

def rowsAt (src : ByteArray) (ws : Words) (f : Format) (area pool : Span)
    (old : Array (Nat × Nat)) (raw : ByteArray) (index : Nat) :
    E {ns // (do let rs ← f.rows (emit src ws) area
                 pathRoleStrings (pool.bytes (emit src ws)) rs)=.ok ns ∧
      ∀ original, pathRoleStrings (pool.bytes src) old=.ok original →
        observePathRole ns=OrdinaryNames.requested raw original} := do
  let rs := planned old index
  let ⟨a⟩ ← fit src pool
  let ⟨num⟩ ← OrdinaryNames.demand (Numeric src ws f area rs) "numeric DYNAMIC row or terminator differs"
  let ⟨read⟩ ← OrdinaryNames.demand (∀ x ∈ rs.toList, pathStringTag x.1=true →
    ((StringTable.mk (pool.bytes src)).lookup x.2).isSome=true) "original referent missing"
  let ⟨r⟩ ← rights src ws (rowReads src pool rs)
  let ⟨before,hb⟩ ← marked (pathRoleStrings (pool.bytes src) old)
  let ⟨names,hn⟩ ← marked (pathRoleStrings (pool.bytes src) rs)
  let ⟨effect⟩ ← OrdinaryNames.demand (observePathRole names=OrdinaryNames.requested raw before) "wrong original selected index"
  return ⟨names,linked_effect num a read r hn,fun x hx => by rw [hb] at hx;cases hx;exact effect⟩

theorem zero_group_bytes (v : View) (ls : List LoadPages)
    (miss : v.runtimeOrigin (some ls) src a 0=.error err) (fit : a≤256^v.format.word) :
    v.runtimeBytes (some ls) (emit src ws) a 0=.ok ByteArray.empty := by
  simp only [View.runtimeBytes,origin_same,miss,Nat.add_zero,Nat.zero_le,decide_true,Bool.and_true,
    decide_eq_true fit]
  simp [need];rfl

/-- Instantiate the component laws at each original declaration and each mapped symbol-count source.
    Fresh election of the roster itself is a separate obligation. -/
def roster (src : ByteArray) (ws : Words) (raw : ByteArray) (s : PathNameSource) : E (Nat × Nat × Nat × Nat) := do
  let v := s.view
  let f := v.format
  let mut linked := 0
  let mut symbols := 0
  let mut mapped := 0
  let mut groups := 0
  let pick := fun (pool : ByteArray) => do
    let some idx := (List.range pool.size).find? (fun i => (StringTable.mk pool).lookup i == some raw)
      | throw "requested spelling absent"
    pure idx
  for sec in v.sections do
    if sec.kind==6 || sec.kind==11 then
      let some pool := v.sections[sec.link]? | throw "missing linked pool"
      if sec.kind==11 then
        let _ ← groupAt src ws f sec.file pool.file
        symbols := symbols+1
      else
        let area := (⟨sec.file.pos,sec.file.len/f.dynamic.size*f.dynamic.size⟩ : Span)
        let _ ← rowsAt src ws f area pool.file (← f.rows src area) raw (←pick (pool.file.bytes src))
        linked := linked+1
  for (_,roles) in s.worlds do
    for r in roles do
      let coord := fun tag => dynamicValue r.rows tag "ambiguous original coordinate" "missing original coordinate"
      let area ← v.runtimeOrigin (some r.layers) src r.extent.pos (r.extent.len/f.dynamic.size*f.dynamic.size)
      let pool ← v.runtimeOrigin (some r.layers) src (←coord 5) (←coord 10)
      let _ ← rowsAt src ws f area pool r.rows raw (←pick (pool.bytes src))
      mapped := mapped+1
      if r.rows.any (fun p => p.1==6) then
        let a ← coord 6
        let c ← v.runtimeNameCounts64 src r.layers r.rows
        let lengths := ((v.sections.filter (fun x => x.kind==11 && x.addr==a)).map (·.file.len)).toList ++
          ([c.sysvDeclared,c.sysvExports,c.gnuExports,some c.rela,some c.jmprel].filterMap id).map (·*f.symbol.size)
        for len in lengths do
          if len==0 then
            match h0 : v.runtimeOrigin (some r.layers) src a 0 with
            | .error _ =>
              let ⟨ok⟩ ← OrdinaryNames.demand (a≤256^f.word) "out-of-range empty runtime group"
              have _ := zero_group_bytes (ws:=ws) v r.layers h0 ok
              groups := groups+1
              continue
            | .ok _ => pure ()
          let tab ← (v.runtimeOrigin (some r.layers) src a len).mapError (fun msg => s!"{msg}: symbols {a} {len}")
          let _ ← groupAt src ws f tab pool
          groups := groups+1
  return (linked,mapped,symbols,groups)
end StoredMeaning
#print axioms StoredMeaning.rowsAt
#print axioms StoredMeaning.groupAt
