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

private def sourceFile? (size : Nat) (before after : Array Entry) (mask : Nat) (piece : Nat × Nat × Nat) := do
  let (q,lo,hi) := piece
  let (flags,pos) ← filePage? before q lo hi
  if flags &&& mask == mask && filePage? after q lo hi == some (flags,pos) && pos+(hi-lo) ≤ size then
    return Area.mk pos (hi-lo)
  else none

/-- Project original virtual subscriptions through each original and prospective
    page map. Both maps must provide the same file bytes and effective flags. -/
def originalFiles? (src : ByteArray) (before after : Array Entry) (pages : List Nat) (areas : List Area)
    (flagsMask := 4) : Option (List Area) :=
  (pieces pages areas).mapM (sourceFile? src.size before after flagsMask)

private theorem member {f : α → Option β} {xs : List α} (h : xs.mapM f = some ys) (m : x ∈ xs) :
    ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => simp at m
  | cons a as ih =>
    cases ha : f a with
    | none => simp [List.mapM_cons,ha] at h
    | some b =>
      cases hs : as.mapM f with
      | none => simp [List.mapM_cons,ha,hs] at h
      | some rest =>
        obtain rfl : b :: rest = ys := by simpa [List.mapM_cons,ha,hs] using h
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨b,.head _,ha⟩
        · obtain ⟨y,hy,eq⟩ := ih hs m
          exact ⟨y,.tail _ hy,eq⟩

/-- Every enrolled virtual piece retains its original effective page permission,
    file origin and bytes after any writes that keep the derived file ranges. -/
theorem original_read (ok : originalFiles? src before after pages areas mask = some fs)
    (atPage : (q,lo,hi) ∈ pieces pages areas) (kept : ∀ a ∈ fs, a.bytes out = a.bytes src) :
    ∃ flags pos, (flags &&& mask) = mask ∧ filePage? before q lo hi = some (flags,pos) ∧
      filePage? after q lo hi = some (flags,pos) ∧ pos+(hi-lo) ≤ src.size ∧
      (Area.mk pos (hi-lo)).bytes out = (Area.mk pos (hi-lo)).bytes src := by
  obtain ⟨a,mem,h⟩ := member ok atPage
  cases e : filePage? before q lo hi with
  | none => simp [sourceFile?,e] at h
  | some v =>
    obtain ⟨flags,pos⟩ := v
    simp [sourceFile?,e] at h
    obtain ⟨⟨⟨perm,map⟩,bound⟩,rfl⟩ := h
    exact ⟨flags,pos,perm,rfl,map,bound,kept _ mem⟩

end ElfTheory.LoadMapping
