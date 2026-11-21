import RowEdit
namespace PackageRpath.Stored
open Patchelf.Elf ClassView StoredNeeded StoredRunpath RetagPackage Action

structure Effect (src wanted out : ByteArray) (keep : List Span) : Prop where
  reads : ∃ mapped linked, RetagPackage.read src = .ok mapped ∧ linkedRead src = .ok linked ∧
    let m := (rowsFor wanted mapped.toList).1.toArray
    let l := (rowsFor wanted linked.toList).1.toArray
    RetagPackage.read out = .ok m ∧ linkedRead out = .ok l ∧
    SelectedPath.active m = some (15,wanted) ∧ SelectedPath.active l = some (15,wanted)
  size : out.size = src.size
  retained : ∀ s ∈ keep, s.bytes out = s.bytes src

theorem Effect.replay (effect : Effect src w out keep) (q : Nat → Q α)
    (h : (q src.size).run src = .ok (v,ss)) (enrolled : ∀ s ∈ ss, s ∈ keep) :
    (q out.size).run out = .ok (v,ss) := by
  rw [effect.size]
  exact (q src.size).replay h (fun s hs => effect.retained s (enrolled s hs))

abbrev site (r : Rights src [] old linkedOld) : Site :=
  ⟨false,r.head.field 0 .value,⟨r.pool.bytes src⟩,⟨r.head.pool.file.bytes src⟩⟩

structure Geometry where
  tags : Words
  cells : List Span
  value : Span

def geometry (r : Rights src [] old linkedOld) : Geometry :=
  ⟨tagWords r.head r.rows, r.rows.zipIdx.flatMap (fun (_,i) => [r.head.field i .tag,r.head.field i .value]),
   r.head.field (((r.rows.zipIdx.findRev? (fun x => path x.1)).map Prod.snd).getD 0) .value⟩

structure Plan where
  words : Words
  frame : List Span
  rows : List Row

def plan (r : Rights src [] old linkedOld) (geo : Geometry) (keep : List Span) (current k : Nat) : Plan := Id.run do
  let words := (if current == k then [] else [(geo.value,encode r.head.v.format geo.value.len k)]) ++ geo.tags
  let frame := r.pool :: r.head.pool.file :: r.head.field r.rows.length .tag ::
    (geo.cells.filter (fun s => !(words.any fun w => w.1==s)) ++ r.trace ++ keep)
  return ⟨words,frame,(rowsFor k r.rows).1⟩

abbrev Enabled (r : Rights src [] old linkedOld) (p : Plan) :=
  Licensed src p.words p.frame ∧ (prefix? src p.words p.frame r.head p.rows).isSome

def pick (s : Site) (w : ByteArray) (current : Nat) (accept : Nat → Bool) :=
  (current::s.codes).find? fun k => s.matchesWindows k (w,w) && accept k

def pickImpl (s : Site) (w : ByteArray) (current : Nat) (accept : Nat → Bool) :=
  let f := fun k => s.matchesWindows k (w,w) && accept k
  if f current then some current else
    (0...(min (min s.runtime.bytes.size s.linked.bytes.size) (256^s.word.len))).iter.find? f

@[csimp] theorem pick_eq_impl : pick = pickImpl := by
  funext s w c f
  simp [pick,pickImpl,Site.codes,List.find?_cons,List.range_eq_toList_rco,
    ← Std.Rco.toList_iter,Std.Iter.find?_toList]
  split <;> simp_all

theorem unavailable (s : Site) (w : ByteArray) (cur : Nat) (accept : Nat → Bool) :
    pick s w cur accept = none ↔ ∀ k ∈ cur::s.codes, s.names k = some (w,w) → accept k = false := by
  simp [pick,List.find?_eq_none,Site.matchesWindows_eq]

private theorem chosen {s : Site} {w : ByteArray} {cur k} {accept : Nat → Bool}
    (h : pick s w cur accept = some k) : s.names k = some (w,w) ∧ accept k := by
  simpa [Site.matchesWindows_eq] using List.find?_some h

private def finish (r : Rights src [] old linkedOld) (geo : Geometry) (keep : List Span)
    (idx : finalText r.rows = some current) (name : (site r).names k = some (w,w))
    (ok : Enabled r (plan r geo keep current k)) :
    {out // Effect src w out keep} := by
  obtain ⟨lic,pref⟩ := ok
  obtain ⟨m,l⟩ : (site r).runtime.lookup k = some w ∧ (site r).linked.lookup k = some w := by
    cases a : (site r).runtime.lookup k <;> cases b : (site r).linked.lookup k <;> simp_all [Site.names]
  obtain ⟨flag,mapped⟩ := readRows _ _ _ m r.rows r.names
  obtain ⟨flagL,linked⟩ := readRows _ _ _ l r.rows r.linkedNames
  let p := plan r geo keep current k
  let fresh : Rights src p.words (rowsFor w old.toList).1.toArray (rowsFor w linkedOld.toList).1.toArray := {r with
    rows := p.rows, frame := p.frame, copied := fun _ hs => by simp [p,plan,hs]
    linkedCopied := by simp [p,plan]
    poolCopied := by simp [p,plan]
    license := lic, scan := ((prefix? ..).get pref).down
    mapped := by simpa [p,plan,RuntimePathStop.pool,coords _ _ 5 (by decide) (by decide),
                   coords _ _ 10 (by decide) (by decide)] using r.mapped
    names := mapped, linkedNames := linked }
  refine ⟨emit src p.words,⟨⟨old,linkedOld,r.fresh,r.linked,fresh.fresh,fresh.linked,active _ _ ?_,active _ _ ?_⟩,emit_size,
    fun s mem => emit_read lic (by simp [plan,mem])⟩⟩
  · rw [←flag,(selected k r.rows).1,idx]; rfl
  · rw [←flagL,(selected k r.rows).1,idx]; rfl

private def requireSome (x : Option α) (err : String) : Except String {a // x = some a} :=
  match x with | none => .error err | some a => .ok ⟨a,rfl⟩

private theorem require_ok (h : x = some a) :
    requireSome x err = .ok ⟨a,h⟩ := by cases h; rfl

def construct (src w : ByteArray) (keep : List Span := []) : Except String {out // Effect src w out keep} := do
  let ⟨(),_,_,r⟩ ← original src
  let ⟨cur,hc⟩ ← requireSome (finalText r.rows) "no original path row"
  let geo := geometry r
  let accept := fun k => decide (Enabled r (plan r geo keep cur k))
  let ⟨_,hk⟩ ← requireSome (pick (site r) w cur accept) "no licensed common stored path index"
  return finish r geo keep hc (chosen hk).1 (of_decide_eq_true (chosen hk).2)

theorem fromOriginal (r : Rights src [] old linkedOld) (h : original src = .ok ⟨(),old,linkedOld,r⟩)
    (idx : finalText r.rows = some cur) (member : k ∈ cur::(site r).codes)
    (name : (site r).names k = some (w,w)) (ok : Enabled r (plan r (geometry r) keep cur k)) :
    ∃ out, construct src w keep = .ok out := by
  let a := fun j => decide (Enabled r (plan r (geometry r) keep cur j))
  cases hk : pick (site r) w cur a with
  | none => exact False.elim (by simpa [a,ok] using (unavailable ..).mp hk k member name)
  | some j =>
    dsimp only [a] at hk
    simp only [construct,h,Bind.bind,Except.bind,require_ok idx,require_ok hk]
    exact ⟨_,rfl⟩

end PackageRpath.Stored
#print axioms PackageRpath.Stored.fromOriginal
