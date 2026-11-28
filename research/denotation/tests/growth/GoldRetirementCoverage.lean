import ElfTheory.Addition

open ElfTheory Editor Editor.Header

def has (xs : List Area) (n : Nat) := xs.any fun a => a.pos ≤ n && n < a.stop
/-- Directory traces may differ outside the released body or at an original X. -/
theorem eq_bodies (p : Nat) (old : ByteArray) (l r : List Area) :
    PathFitting.retireBody p l old = PathFitting.retireBody p r old ↔
      ∀ i, (h : i < old.size) → old[i] ≠ 88 → has l (p+i) = has r (p+i) := by
  rw [ByteArray.ext_iff]
  simp only [PathFitting.retireBody,ByteArray.data_push,Array.push_inj_left,Array.mapIdx_eq_mapIdx_iff]
  change (∀ i, (h : i < old.size) → (if has l (p+i) then old[i] else 88) = (if has r (p+i) then old[i] else 88)) ↔ _
  constructor
  · intro all i h ne
    have atByte := all i h
    cases e : has l (p+i) <;> cases f : has r (p+i) <;> simp_all
  · intro all i h
    by_cases eq : old[i] = 88
    · simp [eq]
    · rw [all i h eq]

def inspect (src : ByteArray) (long : String) (watch : Nat) : Option String := do
  let o ← Removal.original? src
  let [(tag,idx)] := o.rows.filter (fun r => r.1 == 15 || r.1 == 29) | none
  guard (tag == 29)
  let l ← VersionOwners.Runtime.route src
  let base := TableExtent.original l
  let old ← Indirect.spelling (base.bytes src) idx
  let name := old ++ ":".toUTF8 ++ long.toUTF8
  let i ← TableReplacement.acquire? src (fun role n => if role == .runpath then name else n)
  let p ← i.prepare? true
  let file := p.fields.materialize src i.length
  let a := [Area.mk (base.pos+idx) (old.size+1),Area.mk (p.fields.target.pos+idx) (old.size+1)]
  let q t := PoolUses.queryWith t file.size p.layout
  let (_,nobjs) ← ((q a).run file).toOption
  let (_,wobjs) ← ((q p.sites).run file).toOption
  let narrow := (q a).spans file
  let wide := (q p.sites).spans file ++ (PoolUses.query file.size p.layout).spans file
  let actual := fun b => (a.flatMap fun r => (List.range r.len).map (r.pos+·)).filter (has b)
  let mi := (actual narrow).filter (fun x => !(has wide x))
  let pl := (actual wide).filter (fun x => !(has narrow x))
  let new := (wobjs.map (·.1)).filter (fun r => !(nobjs.any fun x => x.1 == r))
  let phys (f : ByteArray) (o : Removal.Original f) : Option (List Area) := do
    return (← Removal.subscribers? f o.root o.rows a) ++ (← ((Editor.ResolutionNote.carrierAreas f.size).run.run f).toOption)
  let siblings ← PathFitting.otherNames? file p.layout .runpath idx
  let common := p.layout.frame ++ p.layout.refs.map (·.word) ++ siblings ++ (← phys src o) ++ (← phys file (← Removal.original? file))
  let tape := fun xs => a.map fun z => (z.pos,PathFitting.retireBody z.pos (common ++ xs) old)
  let winner ← Addition.prepare? src [name] .runpath
  guard ((tape wide).isSuffixOf winner.input.stage)
  let same := tape narrow == tape wide
  let words := p.layout.refs.filter (fun r => r.role == .rpath || r.role == .runpath)
  return s!"site={a.map (·.pos)} keytag={tag} phase={words.map (·.word.pos)} totals={narrow.length}/{wide.length} distinct={narrow.eraseDups.length}/{wide.eraseDups.length} payloads={nobjs.length}/{wobjs.length} extras={new.map (fun r => (r.pos,r.len))} watch={has narrow watch}/{has wide watch} gained={pl} missed={mi} retired-equal={same}"

def main (args : List String) : IO UInt32 := do
  let file :: count :: _ := args | return 2
  let some report := inspect (← IO.FS.readBinFile file) ("/lib/" ++ String.ofList (List.replicate 200 'r')) count.toNat! | return 1
  IO.println report
  return 0
