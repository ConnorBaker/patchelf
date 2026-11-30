import Editor.Header

namespace ElfTheory.LoadMapping
open Editor.Header

private structure Layer where
  active : Bool
  (first last filePage flags : Nat)
  backed : Bool
  zeroFrom : Option Nat
  deriving BEq, DecidableEq, ReflBEq, LawfulBEq

/-- The header fields seen by the file-page reader, including the exact start of a
    zero-filled tail. A wholly file-backed final page has no such boundary. -/
private def layer (q : Nat) (p : Entry) : Layer :=
  ⟨p.kind == 1 && p.extent > 0,p.va/q,(p.va+p.extent-1)/q,p.file.pos/q,p.info,
   p.file.len > 0 && p.file.len ≤ p.extent,
   if p.file.len == p.extent then none else some (p.va+p.file.len)⟩

private def layers (q : Nat) (ps : Array Entry) := (ps.map (layer q)).filter (·.active)
private def owns (q va : Nat) (l : Layer) := l.first ≤ va/q && va/q ≤ l.last

private def origin (q lo hi : Nat) (l : Layer) : Option (Nat × Nat) := do
  guard (l.backed && l.zeroFrom.all (hi ≤ ·))
  return (l.flags,l.filePage*q+(lo-l.first*q))

private theorem elected (ps : Array Entry) (q lo : Nat) :
    (layers q ps).findRev? (owns q lo) = (pageOwner ps q lo).map (layer q) := by
  simp only [layers,Array.findRev?_eq_find?_reverse,← Array.filter_reverse,Array.find?_filter,
    ← Array.map_reverse,Array.find?_map,pageOwner]
  congr 2
  funext p
  simp [layer,owns,Bool.and_assoc]

private theorem lookup (ps : Array Entry) (q lo hi : Nat) :
    filePage? ps q lo hi = (((layers q ps).findRev? (owns q lo)).bind (origin q lo hi)) := by
  rw [elected]
  unfold filePage?
  cases h : pageOwner ps q lo with
  | none => rfl
  | some p =>
    by_cases full : p.file.len = p.extent
    · by_cases fits : 0 < p.extent <;> simp [fileOrigin,origin,layer,full,fits,bind,Option.bind,guard] <;> rfl
    · by_cases fits : 0 < p.file.len ∧ p.file.len ≤ p.extent ∧ hi ≤ p.va+p.file.len <;>
        simp [fileOrigin,origin,layer,full,fits,bind,Option.bind,guard,Bool.and_assoc] <;> rfl

/-- Only page sizes supported by the original image are enrolled. The ordered
    rows retain shadowing, and a fully backed LOAD can extend within its last page. -/
def agrees (original projected : Array Entry) :=
  pageSizes.all fun q => !compatible original q ||
    (compatible projected q && layers q original == layers q projected)

theorem agrees_trans (ab : agrees a b) (bc : agrees b c) : agrees a c := by
  apply List.all_eq_true.mpr
  intro q member
  by_cases ha : compatible a q
  · have ⟨hb,eq⟩ : compatible b q ∧ layers q a = layers q b := by
      simpa [ha] using List.all_eq_true.mp ab q member
    have ⟨hc,eq'⟩ : compatible c q ∧ layers q b = layers q c := by
      simpa [hb] using List.all_eq_true.mp bc q member
    simp [ha,hc,eq.trans eq']
  · simp [ha]

private theorem same (ok : agrees a b) (world : q ∈ pageSizes) (source : compatible a q) :
    layers q a = layers q b := by
  unfold agrees at ok
  have accepted := List.all_eq_true.mp ok q world
  exact (show compatible b q ∧ layers q a = layers q b by simpa [source] using accepted).2

/-- A mapped BSS page keeps its flags even when there is no file origin. -/
theorem pageOwnerFlags_eq (ok : agrees a b) (world : q ∈ pageSizes) (source : compatible a q) (va : Nat) :
    (pageOwner a q va).map (·.info) = (pageOwner b q va).map (·.info) := by
  have projected := congrArg (fun ls => ls.findRev? (owns q va)) (same ok world source)
  change (layers q a).findRev? _ = (layers q b).findRev? _ at projected
  rw [elected,elected] at projected
  simpa [Option.map_map,Function.comp_def,layer] using congrArg (Option.map Layer.flags) projected

theorem filePagesWith_eq (ok : agrees a b) (world : q ∈ pageSizes) (source : compatible a q)
    (flags : Nat → Bool) (off va len : Nat) :
    filePagesWith a q flags off va len = filePagesWith b q flags off va len := by
  have reads : filePage? a q = filePage? b q := by
    funext lo hi
    rw [lookup,lookup,same ok world source]
  simp only [filePagesWith,reads]

def pieces (pages : List Nat) (areas : List Area) :=
  pages.flatMap fun q => areas.flatMap fun a =>
    if a.len == 0 then [] else
      (List.range' (a.pos/q) ((a.stop+q-1)/q-a.pos/q)).map fun n =>
        (q,max a.pos (n*q),min a.stop ((n+1)*q))

private def sourceFile? (size : Nat) (before : Array Entry) (mask : Nat) (piece : Nat × Nat × Nat) := do
  let (q,lo,hi) := piece
  let (flags,pos) ← filePage? before q lo hi
  if flags &&& mask == mask && pos+(hi-lo) ≤ size then
    return Area.mk pos (hi-lo)
  else none

/-- Project original virtual subscriptions onto the permitted file-backed pages. -/
def originalAreas? (size : Nat) (before : Array Entry) (pages : List Nat) (areas : List Area)
    (flagsMask := 4) : Option (List Area) :=
  (pieces pages areas).mapM (sourceFile? size before flagsMask)

abbrev originalFiles? (src : ByteArray) (before : Array Entry) (pages : List Nat) (areas : List Area)
    (flagsMask := 4) := originalAreas? src.size before pages areas flagsMask

private theorem member {f : α → Option β} {xs : List α} (h : xs.mapM f = some ys) (m : x ∈ xs) :
    ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => simp at m
  | cons a as ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨b,head,bs,tail,rfl⟩ := h
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨b,.head _,head⟩
    · obtain ⟨y,hy,eq⟩ := ih tail m
      exact ⟨y,.tail _ hy,eq⟩

/-- The original reader supplies each piece’s effective permission and bounded
    file origin. Keeping the corresponding physical span retains its bytes. -/
theorem original_read (ok : originalFiles? src before pages areas mask = some fs)
    (atPage : (q,lo,hi) ∈ pieces pages areas) (kept : ∀ a ∈ fs, a.bytes out = a.bytes src) :
    ∃ flags pos, (flags &&& mask) = mask ∧ filePage? before q lo hi = some (flags,pos) ∧
      pos+(hi-lo) ≤ src.size ∧
      (Area.mk pos (hi-lo)).bytes out = (Area.mk pos (hi-lo)).bytes src := by
  obtain ⟨a,mem,h⟩ := member ok atPage
  cases e : filePage? before q lo hi with
  | none => simp [sourceFile?,e] at h
  | some v =>
    obtain ⟨flags,pos⟩ := v
    simp [sourceFile?,e] at h
    obtain ⟨⟨perm,bound⟩,rfl⟩ := h
    exact ⟨flags,pos,perm,rfl,bound,kept _ mem⟩

end ElfTheory.LoadMapping
