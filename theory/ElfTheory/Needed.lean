import ElfTheory.NeededRead

namespace ElfTheory.Needed
open Coordinates Indirect NeededRead Editor.Header

abbrev Name := ByteArray
private def byte (b : ByteArray) (i : Nat) := b[i]?.getD 0
private def frozen (l : Layout) (keep : List Nat) (i : Nat) : Bool :=
  keep.contains i || (l.pool :: l.frame).any (fun a => a.pos ≤ i && i < a.stop)

private def agrees (src : ByteArray) (hold : Nat → Bool) (d : Probe Nat UInt8 × UInt8) : Bool :=
  match d with
  | (.inl i,v) => !hold i || byte src i == v
  | (.inr k,v) => k == v

/-- A target occurrence must fit the stored word and agree with its other readers. -/
def admit (src : ByteArray) (l : Layout) (keep : List Nat) (pos v : Nat) : Bool :=
  v < 2^64 && (Word.request pos v).all (agrees src (frozen l keep))

/-- Retain an already-correct index when possible. Otherwise take the first compatible
    occurrence, including occurrences beginning inside another spelling. -/
def index? (src : ByteArray) (l : Layout) (sub : Name → Name) (keep : List Nat) (p : Nat) : Option Nat := do
  let i ← Word.read src p
  let x ← spelling (l.pool.bytes src) i
  let a := admit src l keep p
  if sub x = x ∧ a i then return i
  else choose? (l.pool.bytes src) (sub x) a

def plan? (src : ByteArray) (l : Layout) (sub : Name → Name) (keep : List Nat) :=
  l.slots.mapM fun p => (index? src l sub keep p).map (p,·)

def demands (ps : List (Nat × Nat)) := ps.flatMap fun (p,v) => Word.request p v

private def materialize (src : ByteArray) (q : Request Nat UInt8) :=
  ByteArray.mk (Array.ofFn fun i : Fin src.size => update q (byte src) i.val)

def edit? (src : ByteArray) (sub : Name → Name) (keep : List Nat := []) : Option ByteArray := do
  let l ← route src
  let ps ← plan? src l sub keep
  let q := demands ps
  if Consistent q then return materialize src q else none

def replace? (src : ByteArray) (old newName : Name) (keep : List Nat := []) :=
  edit? src (fun x => if x = old then newName else x) keep

private theorem index_law {src : ByteArray} {l : Layout} (h : index? src l sub keep p = some v) :
    ∃ i x, Word.read src p = some i ∧ spelling (l.pool.bytes src) i = some x ∧
      spelling (l.pool.bytes src) v = some (sub x) ∧ admit src l keep p v := by
  obtain ⟨i,hi,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨i,x,hi,hx,?_⟩
  by_cases stay : sub x = x ∧ admit src l keep p i
  · simp [stay] at h
    subst v
    exact ⟨by simpa only [stay.1] using hx,stay.2⟩
  · simp [stay] at h
    exact ⟨(chosen h).2.2,(chosen h).2.1⟩

private theorem members {ps : List (Nat × Nat)} {slots : List Nat} {f : Nat → Option Nat}
    (h : (slots.mapM (m := Option) fun p => (f p).map (p,·)) = some ps) :
    (∀ p ∈ slots, ∃ v, (p,v) ∈ ps ∧ f p = some v) ∧ (∀ pv ∈ ps, pv.1 ∈ slots ∧ f pv.1 = some pv.2) := by
  induction slots generalizing ps with
  | nil => simp_all
  | cons p slots ih =>
    cases hp : f p with
    | none => simp [List.mapM_cons,hp] at h
    | some v =>
      cases ht : (slots.mapM (m := Option) fun p => (f p).map (p,·)) with
      | none => simp [List.mapM_cons,hp,ht] at h
      | some rest =>
        simp [List.mapM_cons,hp,ht] at h
        subst ps
        obtain ⟨a,b⟩ := ih ht
        constructor
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨_,.head _,hp⟩
          · obtain ⟨i,m,eq⟩ := a x hx; exact ⟨_,.tail _ m,eq⟩
        · rintro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨.head _,hp⟩
          · exact ⟨.tail _ (b x hx).1,(b x hx).2⟩

private theorem map_names {slots : List Nat} {old new : Nat → Option Name} {sub : Name → Name}
    (h : ∀ p ∈ slots, new p = (old p).map sub) :
    slots.mapM new = (slots.mapM old).map (List.map sub) := by
  induction slots with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.mapM_cons,h p (.head _),ih (fun _ m => h _ (.tail _ m))]
    cases old p <;> cases ps.mapM old <;> rfl

private theorem map_some {xs : List α} {f : α → Option β} (h : ∀ x ∈ xs, ∃ y, f x = some y) :
    ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,hy⟩ := h x (.head _)
    obtain ⟨ys,hys⟩ := ih fun _ m => h _ (.tail _ m)
    exact ⟨y :: ys,by simp [List.mapM_cons,hy,hys]⟩

private theorem serialized (src : ByteArray) (q : Request Nat UInt8) :
    (materialize src q).size = src.size ∧
    ∀ i < src.size, byte (materialize src q) i = update q (byte src) i := by
  refine ⟨by exact Array.size_ofFn,?_⟩
  intro i hi
  have h : i < (materialize src q).size := (show (materialize src q).size = src.size from Array.size_ofFn) ▸ hi
  simp only [byte,h,getElem?_pos,Option.getD_some]
  change (Array.ofFn _)[i] = _
  exact Array.getElem_ofFn (h := by simpa using hi)

private theorem window {src out : ByteArray} (sz : out.size = src.size) (a : Area)
    (frame : ∀ i, a.pos ≤ i → i < a.stop → byte out i = byte src i) : a.bytes out = a.bytes src := by
  apply ByteArray.ext_getElem (by simp [Area.bytes,sz])
  intro i ho hs
  have b := ByteArray.getElem_extract_aux ho
  have t := ho
  simp [Area.bytes,sz] at t
  have e := frame (a.pos+i) (by omega) (by omega)
  have b' : a.pos+i < src.size := by omega
  simpa [Area.bytes,ByteArray.getElem_extract,byte,b,b'] using e

/-- An original-file construction. Every byte enrolled by a subscriber is retained.
    Both public name readings parse their own file and preserve dependency order. -/
theorem realizes (src : ByteArray) (r : route src = some l) (plan : plan? src l sub keep = some ps)
    (compatible : Consistent (demands ps)) :
    ∃ out xs, edit? src sub keep = some out ∧ out.size = src.size ∧
      names src = some xs ∧ names out = some (xs.map sub) ∧ ∀ i ∈ keep, out[i]? = src[i]? := by
  let q := demands ps
  let out := materialize src q
  obtain ⟨size,cell⟩ := serialized src q
  change out.size = src.size at size
  change ∀ i < src.size, byte out i = _ at cell
  have pos := members plan
  have data (pv) (mem : pv ∈ ps) := index_law (pos.2 pv mem).2
  have sat := (satisfies_update_iff (demands ps) (byte src)).mpr compatible
  have fixed (i) (hi : frozen l keep i) : byte out i = byte src i := by
    by_cases inside : i < src.size
    · rw [cell i inside]
      by_cases hit : ∃ v, (.inl i,v) ∈ demands ps
      · obtain ⟨v,hv⟩ := hit
        obtain ⟨pv,m,w⟩ := List.mem_flatMap.mp hv
        obtain ⟨_,_,_,_,_,good⟩ := data pv m
        have all := (show _ ∧ (Word.request pv.1 pv.2).all _ = true from by simpa [admit] using good).2
        have eq := List.all_eq_true.mp all (.inl i,v) w
        have ev : byte src i = v := by simpa [agrees,hi] using eq
        exact (sat _ hv).trans ev.symm
      · exact unchanged _ _ _ (by simpa using hit)
    · have h : ¬ i < out.size := by simpa only [size] using inside
      simp [byte,inside,h]
  have area (a : Area) (mem : a ∈ l.pool :: l.frame) : a.bytes out = a.bytes src := by
    apply window size a
    intro i lo hi
    apply fixed
    simp only [frozen,Bool.or_eq_true,List.any_eq_true]
    exact Or.inr ⟨a,mem,by simp [lo,hi]⟩
  have routed := route_stable r size (fun a m => area a (.tail _ m))
  have pool := area l.pool (.head _)
  let old := fun p => (Word.read src p).bind (spelling (l.pool.bytes src))
  let newName := fun p => (Word.read out p).bind (spelling (l.pool.bytes out))
  have step (p) (mem : p ∈ l.slots) : ∃ x, old p = some x ∧ newName p = some (sub x) := by
    obtain ⟨v,m,sel⟩ := pos.1 p mem
    obtain ⟨i,x,hi,hx,target,ad⟩ := index_law sel
    have bounds := slots_in_bounds r p mem
    have val : Word.read out p = some v := by
      apply (Word.read_iff (v := v) (by simpa [admit] using (show v < 2^64 ∧ _ from by simpa [admit] using ad).1)).mpr
      refine ⟨size ▸ bounds,?_⟩
      intro d hd
      have w := sat d (List.mem_flatMap.mpr ⟨(p,v),m,hd⟩)
      rcases d with ⟨c,b⟩; cases c with
      | inl i =>
        have bound := Word.mem_request hd
        exact (cell i (by omega)).trans w
      | inr x => exact w
    exact ⟨x,by simp [old,hi,hx],by simp [newName,val,pool,target]⟩
  obtain ⟨xs,hxs⟩ := map_some fun p h => (step p h).elim fun x eq => ⟨x,eq.1⟩
  have law := map_names (sub := sub) (old := old) (new := newName) fun p h => (step p h).elim fun x e => by rw [e.1,e.2]; rfl
  refine ⟨out,xs,by simp [edit?,r,plan,compatible,q,out],size,?_,?_,?_⟩
  · simpa [names,r,namesAt,old] using hxs
  · simpa [names,routed,namesAt,newName,hxs] using law
  · intro i m
    have e := fixed i (by simp [frozen,m])
    by_cases inside : i < src.size
    · have h : i < out.size := size ▸ inside
      simpa [byte,inside,h] using congrArg some e
    · have h : ¬ i < out.size := by simpa only [size] using inside
      simp [inside,h]


/-- Original active rows and actual pool witnesses, independent of the choice procedure. -/
def Available (src : ByteArray) (l : Layout) (sub : Name → Name) (keep : List Nat) : Prop :=
  ∀ p ∈ l.slots, ∃ i x j, Word.read src p = some i ∧ spelling (l.pool.bytes src) i = some x ∧
    OccursAt (l.pool.bytes src) (sub x) (admit src l keep p) j

/-- Repeated readings of a word may agree on its location. Distinct operands have disjoint extents. -/
def Separated (slots : List Nat) : Prop :=
  ∀ p ∈ slots, ∀ r ∈ slots, p ≠ r → p+8 ≤ r ∨ r+8 ≤ p

private theorem has_plan (resources : Available src l sub keep) : ∃ ps, plan? src l sub keep = some ps := by
  apply map_some
  intro p h
  obtain ⟨i,x,j,hi,hx,hj⟩ := resources p h
  by_cases stay : sub x = x ∧ admit src l keep p i
  · exact ⟨(p,i),by simp [index?,hi,hx,stay]⟩
  · obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp (choose?_isSome.mpr ⟨j,hj⟩)
    exact ⟨(p,k),by simp [index?,hi,hx,stay,hk]⟩

private theorem compatible_words (plan : plan? src l sub keep = some ps) (sep : Separated l.slots) :
    Consistent (demands ps) := by
  have pos := (members plan).2
  have own (pv) (m : pv ∈ ps) : Consistent (Word.request pv.1 pv.2) := by
    obtain ⟨_,_,_,_,_,a⟩ := index_law (pos pv m).2
    apply Word.request_consistent
    exact (show pv.2 < 2^64 ∧ _ from by simpa [admit] using a).1
  constructor
  · intro d h
    obtain ⟨pv,m,w⟩ := List.mem_flatMap.mp h
    exact (own pv m).1 d w
  · intro d hd e he eq
    obtain ⟨⟨p,v⟩,mp,wp⟩ := List.mem_flatMap.mp hd
    obtain ⟨⟨r,u⟩,mr,wr⟩ := List.mem_flatMap.mp he
    by_cases same : p = r
    · subst r
      have vu := Option.some.inj ((pos (p,v) mp).2.symm.trans (pos (p,u) mr).2)
      change v = u at vu
      subst u
      exact (own (p,v) mp).2 d wp e wr eq
    · obtain ⟨i,di⟩ := Word.coordinate_of_mem wp
      rcases d with ⟨a,b⟩; rcases e with ⟨c,k⟩
      change a = .inl i at di
      change a = c at eq
      subst a; subst c
      have bp := Word.mem_request wp
      have br := Word.mem_request wr
      have away := sep p (pos (p,v) mp).1 r (pos (r,u) mr).1 same
      change p ≤ i ∧ i < p+8 at bp
      change r ≤ i ∧ i < r+8 at br
      omega

/-- A resident, compatible spelling for each requested dependency on the original file
    is sufficient. This conclusion includes successful construction and fresh file publication. -/
theorem from_source (src : ByteArray) (routeOk : route src = some l)
    (resources : Available src l sub keep) (separate : Separated l.slots) :
    ∃ out xs, edit? src sub keep = some out ∧ out.size = src.size ∧
      names src = some xs ∧ names out = some (xs.map sub) ∧ ∀ i ∈ keep, out[i]? = src[i]? := by
  obtain ⟨ps,plan⟩ := has_plan resources
  exact realizes src routeOk plan (compatible_words plan separate)

end ElfTheory.Needed
