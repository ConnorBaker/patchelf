import PoolWords
import Patchelf.Elf.NeededReplacement

namespace Patchelf.Elf.NeededReplacement.SourceRequest
open ClassView StoredNeeded

/-- An internal replay trace can enumerate the same source reads in another order. -/
theorem licensed_perm (h : a.Perm b) : Licensed src ws a ↔ Licensed src ws b :=
  ⟨fun x => ⟨x.1,fun s hs => x.2 s (h.mem_iff.mpr hs)⟩,
   fun x => ⟨x.1,fun s hs => x.2 s (h.mem_iff.mp hs)⟩⟩

def versionsAt (p : Selection) (sites : List Site) : Q VersionRequirements :=
  match p.version.map Prod.fst with
  | none => pure []
  | some body => (sites.filter (·.version)).mapM (requirement p.format body)

private theorem load_observed {p : Selection} {file : ByteArray} :
    ∃ trace, (p.load (fun s _ _ => s)).run file = .ok
      (((p.format,p.sites (fun s _ _ => s) (p.runtime.bytes file) (p.linked.bytes file)
        ((p.version.map fun (_,pool,_) => pool.bytes file).getD {})),p.version.map Prod.fst),trace) := by
  cases p with
  | mk f rt ds fields ver =>
    cases ver with
    | none => exact ⟨_,rfl⟩
    | some v => rcases v with ⟨body,pool,extra⟩; exact ⟨_,rfl⟩

private theorem interpretation (geom : (selection file.size).run file = .ok (p,t))
    (sites : p.sites (fun s _ _ => s) (p.runtime.bytes file) (p.linked.bytes file)
        ((p.version.map fun (_,pool,_) => pool.bytes file).getD {}) = ss)
    (versions : (versionsAt p ss).run file = .ok (aux,vs))
    (names : ss.mapM (fun s => decode p.format s (s.word.bytes file)) = .ok old) :
    interpret file = .ok (old,aux) := by
  obtain ⟨tr,loaded⟩ := load_observed (p := p) (file := file)
  rw [sites] at loaded
  change (do
    let (((f,ss),v),_) ← (requirements file.size).run file
    return (← ss.mapM fun s => decode f s (s.word.bytes file),v)) = _
  have sel : (select file.size).run file = .ok (((p.format,ss),p.version.map Prod.fst),t++tr) := by
    simp only [select,selectWith,Bind.bind,thenQ,geom,Except.bind,loaded,pure,Except.pure]
  cases e : p.version.map Prod.fst with
  | none =>
    simp only [versionsAt,e] at versions
    change Except.ok ([],[]) = .ok (aux,vs) at versions
    cases versions
    simp [requirements,sel,thenQ,give,bind,pure,Except.bind,Except.pure,e,names]
  | some body =>
    simp only [versionsAt,e] at versions
    simp [requirements,sel,thenQ,give,bind,pure,Except.bind,Except.pure,e,versions,names]

private def require (p : Prop) [Decidable p] (label : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error label

local instance : DecidableEq Auxiliary := inferInstanceAs (DecidableEq (Nat × Nat × Nat × Names))
local instance : DecidableEq VersionRequirements := inferInstanceAs (DecidableEq (List (Nat × List Auxiliary)))

local instance : DecidableEq Span := fun ⟨p,n⟩ ⟨q,m⟩ => decidable_of_iff (p = q ∧ n = m) (by simp)

local instance : DecidableEq ByteArray := fun ⟨a⟩ ⟨b⟩ => decidable_of_iff (a = b) (by simp)

abbrev Ref := Bool × Span × Span

def refs (p : Selection) : List Ref := p.sites (fun s _ pool => (s.version,s.word,pool)) {} {} {}

def openRef (p : Selection) (file : ByteArray) (e : Ref) : Site :=
  ⟨e.1,e.2.1,⟨p.runtime.bytes file⟩,⟨e.2.2.bytes file⟩⟩

private theorem open_refs (p : Selection) (file : ByteArray) :
    p.sites (fun s _ _ => s) (p.runtime.bytes file) (p.linked.bytes file)
      ((p.version.map fun (_,pool,_) => pool.bytes file).getD {}) = (refs p).map (openRef p file) := by
  cases p with
  | mk f rt ds dsWords v =>
    cases v with
    | none => simp [Selection.sites,refs,openRef,List.map_map,Function.comp_def]
    | some x =>
      rcases x with ⟨body,vs,versionWords⟩
      simp [Selection.sites,refs,openRef,List.map_map,Function.comp_def]

/-- A numeric operand is an assigned word or its licensed original bytes. -/
private def wordAt (src : ByteArray) (ws : Words) (lic : Licensed src ws []) (s : Span) :
    Except String {b // s.bytes (emit src ws) = b} := do
  if let some a := (ws.find? (fun (w : Span × ByteArray) => decide (w.1 = s))).attach then
    have member := List.mem_of_find?_eq_some a.property
    have same : a.val.1 = s := of_decide_eq_true (List.find?_some (p := fun (w : Span × ByteArray) => decide (w.1 = s)) a.property)
    return ⟨a.val.2, (congrArg (fun q : Span => q.bytes (emit src ws)) same.symm).trans (emit_word lic member)⟩
  let ⟨keep⟩ ← require (Licensed src ws [s]) "retained index changes"
  return ⟨s.bytes src,emit_read keep (by simp)⟩

/-- Realize a wanted name by its original, terminated read or its exact assigned spelling. -/
private def nameAt (src : ByteArray) (ws : Words) (lic : Licensed src ws [])
    (s : Span) (i : Nat) (name : ByteArray) :
    Except String (PLift ((StringTable.mk (s.bytes (emit src ws))).lookup i = some name)) := do
  let region := NeededSpellingProof.window s i name
  if old : (StringTable.mk (s.bytes src)).lookup i = some name then
    if h : Licensed src ws [region] then
      return ⟨NeededSpellingProof.retained h s i old (by simp [region])⟩
  let ⟨room⟩ ← require (i+name.size+1 ≤ s.len) "spelling exceeds selected pool"
  let ⟨hit⟩ ← require ((ws.any fun (x : Span × ByteArray) => decide (x.1 = region ∧ x.2 = name.push 0)) = true)
    "no matching source reading or assigned spelling"
  have placed : (region,name.push 0) ∈ ws := by
    obtain ⟨⟨_,_⟩,hm,h⟩ := List.any_eq_true.mp hit
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true h
    exact hm
  let ⟨complete⟩ ← require ((StringTable.findNullFrom name 0 0).getD name = name) "embedded NUL"
  return ⟨(NeededSpellingProof.written lic s i name room placed).trans (congrArg some complete)⟩

private def localNames (src : ByteArray) (ws : Words) (lic : Licensed src ws []) (p : Selection) :
    (es : List Ref) → (want : List Value) → Except String (PLift
      ((es.map (openRef p (emit src ws))).mapM (fun s => decode p.format s (s.word.bytes (emit src ws))) =
        .ok want))
  | [],[] => return ⟨rfl⟩
  | e::es,(isVer,rt,sh)::names => do
    let ⟨tag⟩ ← require (e.1 = isVer) "different dependency or provider occurrence"
    let ⟨b,encoded⟩ ← wordAt src ws lic e.2.1
    let ⟨rname⟩ ← nameAt src ws lic p.runtime (index p.format b) rt
    let ⟨sname⟩ ← nameAt src ws lic e.2.2 (index p.format b) sh
    let ⟨rest⟩ ← localNames src ws lic p es names
    have read : decode p.format (openRef p (emit src ws) e) (e.2.1.bytes (emit src ws)) =
        .ok (isVer,rt,sh) := by
      simp only [openRef,decode,Site.names,encoded,rname,sname,tag,bind,Option.bind,pure]
    return ⟨by simp only [List.map_cons,List.mapM_cons]; rw [show (openRef p (emit src ws) e).word=e.2.1 from rfl,read]; rw [rest]; rfl⟩
  | _,_ => throw "different number of dependency and provider occurrences"

private theorem version_rows (p : Selection) (rt a b v : ByteArray) :
    ((p.sites (fun s _ _ => s) rt a v).filter (·.version)) =
    ((p.sites (fun s _ _ => s) rt b v).filter (·.version)) := by
  simp only [Selection.sites,List.filter_append]
  congr 1
  induction p.dependencies with
  | nil => rfl
  | cons _ _ ih => simpa only [List.map_cons,List.filter_cons,Bool.false_eq_true,↓reduceIte] using ih

private def originalSites (p : Selection) (src : ByteArray) :=
  p.sites (fun s _ _ => s) (p.runtime.bytes src) (p.linked.bytes src)
    ((p.version.map fun (_,s,_) => s.bytes src).getD {})

/-- On the original, elect owners, license each new or retained name with its NUL,
    and replay unchanged version-provider and auxiliary metadata. -/
def qualify (src : ByteArray) (ws : Words) (r : Request) :
    Except String (PLift (r.check (emit src ws) = .ok ())) := do
  let ⟨hasRuntime⟩ ← require (r.hasRuntime = true) "requires a mapped DYNAMIC"
  let ⟨(p,selectors),elected⟩ ← marked ((selection src.size).run src)
  let ⟨stable⟩ ← require (Licensed src ws selectors) "a selector changes"
  let lic : Licensed src ws [] := ⟨stable.1,by simp⟩
  let ⟨names⟩ ← localNames src ws lic p (refs p) r.wanted.1
  let ⟨rt⟩ ← require (Licensed src ws [p.runtime]) "runtime version pool changes"
  let ⟨ver⟩ ← require (Licensed src ws (p.version.toList.map (fun (_,s,_) => s))) "version pool changes"
  let ⟨(aux,reads),original⟩ ← marked ((versionsAt p (originalSites p src)).run src)
  let ⟨freeze⟩ ← require (Licensed src ws reads) "version metadata changes"
  let ⟨wanted⟩ ← require (aux = r.wanted.2) "different original version requirements"
  have geom := (selection src.size).replay elected (fun s h => emit_read stable h)
  have again := (versionsAt p (originalSites p src)).replay original (fun s h => emit_read freeze h)
  have vbytes : (p.version.map fun (_,s,_) => s.bytes (emit src ws)).getD {} =
      (p.version.map fun (_,s,_) => s.bytes src).getD {} := by
    cases h : p.version with
    | none => rfl
    | some v => rcases v with ⟨body,s,fields⟩; exact emit_read ver (by simp [h])
  have same : versionsAt p (originalSites p (emit src ws)) = versionsAt p (originalSites p src) := by
    unfold originalSites
    rw [vbytes,emit_read (s := p.runtime) rt (by simp)]
    unfold versionsAt
    split
    · rfl
    · rw [version_rows p _ _ (p.linked.bytes src)]
  have result := interpretation (file := emit src ws) (p := p)
    (by simpa only [emit_size] using geom) (ss := originalSites p (emit src ws)) rfl (same ▸ again)
    (by simpa only [originalSites,open_refs] using names)
  return ⟨by simp [Request.check,checkObservation,hasRuntime,result,wanted,bind,Except.bind,pure,Except.pure]⟩

end Patchelf.Elf.NeededReplacement.SourceRequest
