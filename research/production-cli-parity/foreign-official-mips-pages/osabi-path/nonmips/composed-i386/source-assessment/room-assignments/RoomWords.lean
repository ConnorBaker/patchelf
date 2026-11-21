import RoomScalar
open Patchelf Elf ClassView StoredNeeded
open Patchelf.Research Growth ClassWrites ProductionInsertion
namespace PoolAppend
abbrev Word := Span × ByteArray
def assignment (f : Format) (o : Origin) (delta : Nat) : Word :=
  let s := o.schema.locate o.slot o.base
  (s,writtenBytes f s.len (o.value+delta))
def update (f : Format) (cut delta : Nat) (o : Origin) (buf : ByteArray) : Except String (ForInStep ByteArray) :=
  if o.value≥cut then do
    return .yield (← f.put buf o.schema o.base o.slot (o.value+delta))
  else pure (.yield buf)

def schedule (f : Format) (cut d : Nat) (origins : List Origin) : Words :=
  (origins.filterMap (fun o => if o.value≥cut then some (assignment f o d) else none)).reverse

theorem emit_append (src : ByteArray) (xs ys : Words) : emit src (xs++ys)=emit (emit src ys) xs :=
  List.foldr_append ..

theorem writes (f : Format) (os : List Origin) (src : ByteArray) (cut d : Nat)
    (fit : ∀o∈os, cut≤o.value → Fits o.schema o.base src.size o.slot (o.value+d)) :
    forIn os src (update f cut d)=.ok (emit src (schedule f cut d os)) := by
  induction os generalizing src with
  | nil => rfl
  | cons o os ih =>
    rw [List.forIn_cons]
    by_cases active : cut≤o.value
    · have put := field_assignment f src _ _ _ _ (fit o List.mem_cons_self active)
      have step : update f cut d o src=.ok (.yield (emit src [assignment f o d])) := by
        simp [update,active,put,assignment,bind,Except.bind,pure,Except.pure]
      rw [step]
      change forIn os (emit src [assignment f o d]) (update f cut d)=_
      rw [ih (emit src [assignment f o d]) (by simpa only [emit_size] using fun x hx => fit x (List.mem_cons_of_mem _ hx))]
      simp [schedule,active,List.reverse_cons,emit_append]
    · have step : update f cut d o src=.ok (.yield src) := by simp [update,active,pure,Except.pure]
      rw [step]
      change forIn os src (update f cut d)=_
      rw [ih src (fun x hx => fit x (List.mem_cons_of_mem _ hx))]
      simp [schedule,active]

def programOrigins (v : View) (src : ByteArray) := (List.range v.segments.size).map (progOrigin v src)
def sectionOrigins (v : View) (src : ByteArray) := (List.range v.sections.size).map (secOrigin v src)
def roomWords (v : View) (src : ByteArray) (cut d : Nat) :=
  schedule v.format cut d (sectionOrigins v src) ++ schedule v.format cut d (programOrigins v src) ++
    schedule v.format cut d (headerOrigins v)

set_option maxHeartbeats 1000000 in
theorem room_assignment (v : View) (src : ByteArray) (area : Span) (page : Nat)
    (resources : FitsGeometry v src area page p) (occupied : free v src area=false) :
    let d := advance v src area page
    makeRoom v src src area page=.ok (d,emit src (roomWords v src area.pos d)) := by
  intro d
  obtain ⟨headers,sections,branch⟩ := resources
  obtain ⟨cut,budget,heads,progs,secs⟩ := branch occupied
  unfold makeRoom
  rw [afterCheck]
  · rw [afterCheck]
    · change (if free v src area then _ else _)=_
      simp only [occupied,Bool.false_eq_true,if_false,cut,need,pure_bind]
      rw [align_eq]
      simp only [ite_true,pure_bind,okBind,align_eq]
      have dEq : Layout.roundUp area.len (alignment v src area.pos page)=d := by simp [d,advance,occupied]
      have bd : decide (d≤16*1024*1024)=true := decide_eq_true budget
      simp only [show Layout.roundUp area.len ((List.range v.sections.size).foldl _ ((List.range v.segments.size).foldl _ page)) = d from dEq,bd,ite_true,pure_bind]
      let hd := schedule v.format area.pos d (headerOrigins v)
      let ph := schedule v.format area.pos d (programOrigins v src)
      let sh := schedule v.format area.pos d (sectionOrigins v src)
      have h := writes v.format (headerOrigins v) src area.pos d (fun o ho eligible => (heads o ho eligible).1)
      have a := writes v.format (programOrigins v src) (emit src hd) area.pos d (by
        rintro o member ge
        obtain ⟨i,ix,rfl⟩ := List.mem_map.mp member
        simpa only [emit_size] using (progs ⟨i,List.mem_range.mp ix⟩ ge).1)
      have b := writes v.format (sectionOrigins v src) (emit (emit src hd) ph) area.pos d (by
        rintro o member ge
        obtain ⟨i,ix,rfl⟩ := List.mem_map.mp member
        simpa only [emit_size] using (secs ⟨i,List.mem_range.mp ix⟩ ge).1)
      rw [headerOrigins,List.forIn_map] at h
      rw [programOrigins,List.forIn_map] at a
      rw [sectionOrigins,List.forIn_map] at b
      simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_one_sub_one,
        Nat.div_one,←List.range_eq_range']
      change (do
        let x ← forIn [(Slot.phoff,v.pht.pos),(.shoff,v.sht.pos)] src (fun (x : Slot × Nat) => update v.format area.pos d ⟨v.format.header,0,x.1,x.2⟩)
        let y ← forIn (List.range v.segments.size) x (fun i => update v.format area.pos d (progOrigin v src i))
        let z ← forIn (List.range v.sections.size) y (fun i => update v.format area.pos d (secOrigin v src i))
        pure (d,z))=_
      rw [h]
      change (do
        let y ← forIn (List.range v.segments.size) (emit src hd) (fun i => update v.format area.pos d (progOrigin v src i))
        let z ← forIn (List.range v.sections.size) y (fun i => update v.format area.pos d (secOrigin v src i))
        pure (d,z))=_
      rw [a]
      change (do
        let z ← forIn (List.range v.sections.size) (emit (emit src hd) ph) (fun i => update v.format area.pos d (secOrigin v src i))
        pure (d,z))=_
      rw [b]
      simp only [roomWords,emit_append,okBind]
      rfl
    · intro i
      rw [Array.getElem?_eq_getElem i.isLt]
      exact needStep _ _ (sections i)
  · intro i
    rw [Array.getElem?_eq_getElem i.isLt]
    exact needStep _ _ (headers i)
end PoolAppend
#print axioms PoolAppend.room_assignment
