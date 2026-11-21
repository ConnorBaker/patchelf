import Package

namespace PackageRpath.Stored
open Patchelf.Elf ClassView StoredNeeded StoredRunpath RetagPackage Action

/-- Keep an already suitable raw index; otherwise reuse the stored provider chooser. -/
def choose (s : Site) (wanted : ByteArray) (current : Nat) :=
  if s.names current = some (wanted,wanted) then some current else s.choose (wanted,wanted)

theorem unavailable (s : Site) (w : ByteArray) (i : Nat) :
    choose s w i = none ↔ s.names i ≠ some (w,w) ∧
      ∀ j < min (min s.runtime.bytes.size s.linked.bytes.size) (256^s.word.len),
        s.names j ≠ some (w,w) := by
  by_cases h : s.names i = some (w,w) <;>
    simp [choose,h,Site.choose,Site.codes,List.find?_eq_none,List.mem_range]

structure Effect (src wanted out : ByteArray) : Prop where
  reads : ∃ before after, RetagPackage.read src = .ok before ∧ linkedRead src = .ok before ∧
    setLastString? (before.map promote) 15 wanted = some after ∧
    RetagPackage.read out = .ok after ∧ linkedRead out = .ok after ∧ SelectedPath.active after = some (15,wanted)

abbrev indexSite (r : Rights src [] old) (i : Nat) : Site :=
  ⟨false,r.head.field i .value,⟨r.pool.bytes src⟩,⟨r.head.pool.file.bytes src⟩⟩

def lastPath (rows : List Row) := rows.zipIdx.findRev? fun x => x.1.1==15 || x.1.1==29

structure Plan where
  words : Words
  rows : List Row
  untouched : List Span

def plan (r : Rights src [] old) (i current k : Nat) : Plan := Id.run do
  let value := r.head.field i .value
  let words := (if current == k then [] else [(value,encode r.head.v.format value.len k)]) ++ tagWords r.head r.rows
  let rows := (r.rows.map promote).set i (15,k)
  let cells := r.rows.zipIdx.flatMap fun (_,j) => [r.head.field j .tag,r.head.field j .value]
  return ⟨words,rows,r.head.field rows.length .tag :: cells.filter (fun s => !(words.any fun w => w.1==s))⟩

def Plan.frame (p : Plan) (r : Rights src [] old) := r.pool :: r.head.pool.file :: (p.untouched ++ r.trace)

private instance {x : Except String α} {a : α} [DecidableEq α] : Decidable (x = .ok a) := by
  cases x with
  | error => exact isFalse (fun h => nomatch h)
  | ok v => exact decidable_of_iff (v=a) (by simp)

deriving instance DecidableEq for Span

abbrev Enabled (r : Rights src [] old) (p : Plan) (g : Array (Nat × ByteArray)) (w : ByteArray) :=
  Licensed src p.words (p.frame r) ∧ (prefix? src p.words (p.frame r) r.head p.rows).isSome ∧
  RuntimePathStop.pool r.head src.size p.rows = .ok r.pool ∧
  refStrings (r.pool.bytes src) p.rows.toArray = .ok g ∧
  refStrings (r.head.pool.file.bytes src) p.rows.toArray = .ok g ∧ SelectedPath.active g = some (15,w)

private def finish (r : Rights src [] old) (p : Plan) (g : Array (Nat × ByteArray))
    (hg : setLastString? (old.map promote) 15 w = some g) (ok : Enabled r p g w) :
    {out // Effect src w out} :=
  let ⟨lic,pref,coords,mapped,linked,active⟩ := ok
  let out : Rights src p.words g := { r with
    rows := p.rows, frame := p.frame r, copied := fun _ hs => by simp [Plan.frame,hs],
    linkedCopied := by simp [Plan.frame], poolCopied := by simp [Plan.frame],
    license := lic, scan := ((prefix? ..).get pref).down,
    mapped := coords, names := mapped, linkedNames := linked }
  ⟨emit src p.words,⟨old,g,r.fresh,r.linked,hg,out.fresh,out.linked,active⟩⟩

def construct (src wanted : ByteArray) : Except String {out // Effect src wanted out} := do
  let ⟨(),old,r⟩ ← original src
  let some (row,i) := lastPath r.rows | throw "no original path row"
  let some k := choose (indexSite r i) wanted row.2 | throw "no common stored path index"
  let ⟨g,hg⟩ ← stored (setLastString? (old.map promote) 15 wanted)
  let p := plan r i row.2 k
  if ok : Enabled r p g wanted then return finish r p g hg ok
  else throw "unlicensed path fields or incompatible original reads"

theorem fromOriginal {r : Rights src [] old}
    (source : original src = .ok ⟨(),old,r⟩) (row : lastPath r.rows = some (v,i))
    (index : choose (indexSite r i) w v.2 = some k)
    (names : setLastString? (old.map promote) 15 w = some g)
    (ok : Enabled r (plan r i v.2 k) g w) :
    ∃ out, construct src w = .ok out ∧ out.val = emit src (plan r i v.2 k).words := by
  have hs : stored (setLastString? (old.map promote) 15 w) = .ok ⟨g,names⟩ := by
    generalize he : setLastString? (old.map promote) 15 w = z at *
    cases names; rfl
  simp only [construct,source,Bind.bind,Except.bind,row,index,hs]
  rw [dif_pos ok]
  exact ⟨_,rfl,by obtain ⟨_,_,_,_,_,_⟩ := ok; rfl⟩

end PackageRpath.Stored
#print axioms PackageRpath.Stored.fromOriginal
