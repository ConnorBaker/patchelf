import Scheduled
open Editor.Header

structure Covered (src : ByteArray) (va off size atFile n : Nat) where
  headers : Area × Array Entry
  elected : table src (src.extract 0 64) true = .ok headers
  i : Fin headers.2.size
  old : loaded? headers.2 4096 va src = some 0
  kept : let p := headers.2[i.val]
    let j := off/4096*4096+(va-p.va/4096*4096)-atFile
    ∀ (earlier : Array Entry) (move : Entry → Area) (before after : Writes) (copied payload : ByteArray) (base : Nat),
    base+copied.size = atFile → base ≤ (before.foldl WindowFile.put (WindowFile.original src)).len →
    (∀ w ∈ after, base+copied.size+j+1 ≤ w.1 ∨ w.1+w.2.size ≤ base+copied.size+j) →
    let new := {p with file := ⟨off,size⟩, extent := size}
    let raw := copied ++ ⟨Array.replicate n 0⟩ ++ payload
    loaded? (earlier.push new ++ (headers.2.extract (i.val+1)).map (fun x => {x with file := move x})) 4096 va (emit src (before++(base,raw)::after)) = some 0

/-- The qualifier consumes the original header and the chosen destination coordinates.
    It proves the observation for every pair of earlier header rows and all file bodies
    with the chosen zero interval. -/
def qualify (src : ByteArray) (va off size atFile n : Nat) : Except String (Covered src va off size atFile n) := do
  let ⟨t,read⟩ ← MonadAttach.attach (m := ExceptT String Id) (table src (src.extract 0 64) true)
  let ps := t.2
  let some i := ps.findIdx? (fun p => p.kind == 1 && p.info &&& 2 != 0) | throw "no writable LOAD"
  let some ⟨p,hrow⟩ := ps[i]?.attach | throw "no row"
  if !compatible ps 4096 || off%4096 != p.va%4096 then throw "incompatible original or proposed 4 KiB LOAD"
  let rest := ps.extract (i+1)
  let origin := off/4096*4096+(va-p.va/4096*4096)
  if h : rest.toList.all (·.kind != 1) ∧ p.kind = 1 ∧ p.info &&& 4 ≠ 0 ∧ p.file.len < p.extent ∧
      p.va+p.file.len ≤ va ∧ p.va/4096 ≤ va/4096 ∧ va/4096 ≤ (p.va+p.extent-1)/4096 ∧
      p.extent ≤ size ∧ atFile ≤ origin ∧ origin < atFile+n then
    let ⟨hs,hk,hr,hb,hf,hl,hu,hg,lo,hi⟩ := h
    have hiRow : i < ps.size := by
      obtain ⟨hidx,_⟩ := getElem?_eq_some_iff.mp hrow
      exact hidx
    have exactRow : ps[i] = p := by simp_all
    have original : (ps.extract 0 i).push p ++ rest = ps := by
      rw [← exactRow,Array.push_extract_getElem]; simp [rest,Nat.max_eq_right hiRow]

    have geom (earlier : Array Entry) (move : Entry → Area) := exposed_at (ps.extract 0 i) earlier rest move p 4096 va off size src
      (fun x hx => by simpa using List.all_eq_true.mp hs x (by simpa using hx)) hk hr hb hf ⟨hl,hu⟩ hg
    have beginRead : loaded? ps 4096 va src = some 0 := by simpa [original] using (geom #[] Entry.file).1
    let j := origin-atFile
    return ⟨t,read,⟨i,hiRow⟩,beginRead,by
      dsimp only
      rw [exactRow]
      intro earlier move before after copied payload base start fits apart
      have phys := written_zero src copied payload base n j before after fits (by dsimp [j]; omega) apart
      have eq : base+copied.size+j = origin := by dsimp [j]; omega
      rw [eq] at phys
      exact ((geom earlier move).2 _).trans phys⟩
  throw "no constructed zero at this subscription"
