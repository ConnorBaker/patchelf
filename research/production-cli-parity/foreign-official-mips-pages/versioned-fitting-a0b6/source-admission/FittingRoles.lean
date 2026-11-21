import SonameProjection
import RewriteEmit
import SlotName
open Patchelf.Elf ClassView StoredNeeded
open Patchelf.Research Soname PathRange FreshPath

set_option linter.unusedSimpArgs false
namespace MipsStationary

abbrev visible (req : ByteArray) := (StringTable.findNullFrom req 0 0).getD req
abbrev W (src : ByteArray) (pool : Span) (ix n : Nat) (req : ByteArray) : Words :=
  let s := Span.mk (pool.pos+ix) (n+1)
  [(s,rewritePathRange (s.bytes src) 0 n req)]

def sourceRef (orig req : ByteArray) (r : Nat × Nat) : Except String (Option (Nat × ByteArray)) :=
  if stringRefTag r.1 then
    if pathTag r.1 then pure (some (15,visible req)) else some <$> readRef orig r
  else pure none

def rights (orig req : ByteArray) (ix n : Nat) (r : Nat × Nat) : Bool :=
  if !stringRefTag r.1 then true else if pathTag r.1 then r.1 == 15 && r.2 == ix else
    match (StringTable.mk orig).lookup r.2 with
    | none => false
    | some name => decide (NameAgreement orig req ix (ix+n) r.2 name)

private theorem withinRows {f g : α → Except String (Option β)} (rows : Array α)
    (eq : ∀ r ∈ rows, f r = g r) : rows.filterMapM f = rows.filterMapM g := by
  cases rows with
  | mk xs =>
    simp only [List.filterMapM_toArray] 
    suffices xs.filterMapM f = xs.filterMapM g by rw [this]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.filterMapM_cons,List.filterMapM_cons,eq x (by simp),ih (fun r hr => eq r (by simpa using Or.inr hr))]

theorem refs_fit (orig req : ByteArray) (ix n : Nat) (rows : Array (Nat × Nat))
    (bound : ix+n < orig.size) (fit : req.size ≤ n)
    (slot : ((rewritePathRange orig ix (ix+n) req).extract ix (ix+req.size+1)) = req.push 0)
    (ok : rows.all (rights orig req ix n) = true) :
    refStrings (rewritePathRange orig ix (ix+n) req) rows = rows.filterMapM (sourceRef orig req) := by
  apply withinRows
  intro r mem
  have good := Array.all_eq_true_iff_forall_mem.mp ok r mem
  by_cases h : stringRefTag r.1 = true
  · by_cases p : pathTag r.1 = true
    · obtain ⟨a,b⟩ : r.1 = 15 ∧ r.2 = ix := by simpa [rights,h,p] using good
      simp [sourceRef,h,p,readRef,b,StringTable.lookup_of_stored_bytes _ _ _ slot,a,visible,pathTag,stringRefTag,pure,Except.pure,Functor.map,Except.map]
    · cases l : (StringTable.mk orig).lookup r.2 with
      | none => simp [rights,h,p,l] at good
      | some name =>
        have keep : NameAgreement orig req ix (ix+n) r.2 name := by simpa [rights,h,p,l] using good
        have after := rewrite_keeps_name l (by omega : ix ≤ ix+n) bound (by omega : req.size ≤ ix+n-ix) keep
        simp [sourceRef,h,p,readRef,l,after]
  · simp [sourceRef,h]

def requested (req : ByteArray) (ys : List Refs) := ys.map (·.map fun (k,val) => if pathTag k then (15,visible req) else (k,val))

def readRoles (src req : ByteArray) (v : View) (orig : view src = .ok v)
    (ix n : Nat) : Except String (Σ pool : Span, {refs : List Refs //
      let out := emit src (W src pool ix n req)
      v.stringRoles src = .ok refs ∧ (do let u ← view out; u.stringRoles out) = .ok (requested req refs)}) := do
  let ⟨fmt,hfmt⟩ ← marked (identify src)
  let ⟨format⟩ ← demand (fmt.wide = v.format.wide ∧ fmt.msb = v.format.msb) "format"
  have eq : fmt = v.format := by cases fmt; cases hh : v.format; simp_all
  let ⟨ns,hns⟩ ← stored (v.sections[v.names]?)
  let ⟨dyn,hd⟩ ← marked (v.section src ".dynamic")
  let ⟨pool,hp⟩ ← marked (v.section src ".dynstr")
  let ws := W src pool.file ix n req
  let ⟨frame⟩ ← demand (Licensed src ws (MappedElection.support src v)) "selector"
  let ⟨names⟩ ← demand (Licensed src ws [ns.file]) "section names"
  let ⟨shape⟩ ← demand ((dyn.kind == 6 && pool.kind == 3 && v.sections[dyn.link]? == some pool) = true ∧ dyn.kind ≠ 8 ∧
    (v.i386Pages src).isNone = true ∧ pool.file.pos+pool.file.len ≤ src.size ∧ ix+n < pool.file.len ∧ req.size = n) "fitting layout"
  let ⟨link,kind,pages,backed,inside,exactSize⟩ := shape
  let origPool := pool.file.bytes src
  let rows ← v.format.rows src dyn.file
  let ⟨rs,hr⟩ ← qualifyRows v.format src ws dyn.file rows.size
  let ⟨i,hi⟩ ← marked (uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC")
  let ⟨hi'⟩ ← demand (i < v.segments.size) "program index"
  let p := v.format.field src v.format.program (v.phBase i)
  let ⟨area,ha⟩ ← marked (v.backing src (p .address) (p .fileSize))
  let ⟨tab⟩ ← demand (area = dyn.file ∧ area.pos = p .offset) "direct table owner"
  let ⟨va,hva⟩ ← marked (dynamicValue rs 5 coordinate missing)
  let ⟨len,hlen⟩ ← marked (dynamicValue rs 10 coordinate missing)
  let ⟨pa,hpa⟩ ← marked (v.backing src va len)
  let ⟨owner⟩ ← demand (pa = pool.file) "direct pool owner"
  let s := Span.mk (pool.file.pos+ix) (n+1)
  let ⟨bytes⟩ ← demand (rewritePathRange (s.bytes src) 0 n req = req.push 0) "counted slot"
  let ⟨rightsOK⟩ ← demand (rs.all (rights origPool req ix n) = true) "original string occurrence"
  let ⟨xs,read⟩ ← marked (rs.filterMapM (sourceRef origPool req))
  let ⟨ys,original⟩ ← marked (v.stringRoles src)
  let effect := requested req ys
  let ⟨wanted⟩ ← demand ([xs,xs] = effect) "original role association"
  have geometry := MappedElection.selectors src ws v (eq ▸ hfmt) orig frame
  have direct := geometry.2.1.trans (Option.isNone_iff_eq_none.mp pages)
  have within : ix+n < origPool.size := by simpa [origPool,Span.bytes,Nat.min_eq_left backed] using inside
  have slot := (pool_frame src req pool.file ix n backed inside).2
  have spell := refs_fit origPool req ix n rs within (by omega) (by simpa only [exactSize] using slot.trans bytes) rightsOK
  have content := emit_pool src req pool.file ix n backed inside
  have fields : v.format.field (emit src ws) v.format.program (v.phBase i) = p := program_field v src ws frame i hi' 
  have t := tab.1 ▸ ha
  have pp := owner ▸ hpa
  have pos := tab.1 ▸ tab.2
  have reads : refStrings (pool.file.bytes (emit src ws)) rs = .ok xs := by
    rw [show pool.file.bytes (emit src ws) = rewritePathRange origPool ix (ix+n) req from content]
    exact spell.trans read
  have linked : v.dynamicStrings (emit src ws) = .ok xs := by
    simp [View.dynamicStrings,section_same v src ws ns hns names,hd,hp,kind,link,hr,reads,bind,Except.bind,pure,Except.pure]
  have td : v.backing src (p .address) (p .fileSize) = .ok dyn.file := t
  have atPos : dyn.file.pos = p .offset := pos
  have rr : v.directStringRole (emit src ws) originError coordinate missing = .ok ⟨dyn.file,rs,pool.file⟩ := by
    simp [View.directStringRole,hi,fields,backing v src ws frame,td,atPos,hr,hva,hlen,pp,need,bind,Except.bind,pure,Except.pure]
  have runtime : runtimeStrings v (emit src ws) = .ok xs := by
    simp [runtimeStrings,direct,show v.directStringRole (emit src ws) _ _ _ = _ from rr,reads,bind,Except.bind,pure,Except.pure]
  return ⟨pool.file,ys,original,by
    change ((view (emit src ws)) >>= (fun u => u.stringRoles (emit src ws))) = .ok effect
    rw [← wanted]
    simp [geometry.1,View.stringRoles,linked,direct,runtime,bind,Except.bind,pure,Except.pure]⟩
end MipsStationary
