import ElfTheory.FirstPathPublication
import ElfTheory.CacheBuild
open ElfTheory Editor Header Addition

/-- An explicit scheduled write with original capacity and disjoint later writes. -/
def visits (src : ByteArray) (ws : Writes) (pos : Nat) (value : ByteArray) : Bool :=
  ws.zipIdx.any fun (w,k) => w == (pos,value) &&
    CacheBuild.room (emit src (ws.take k)) value pos (ws.drop (k+1)) []

theorem visits_supplies (h : visits src ws pos value) : WritesWindow src ws pos value := by
  obtain ⟨⟨w,k⟩,m,ok⟩ := List.any_eq_true.mp h
  obtain ⟨rfl,room⟩ := (by simpa only [Bool.and_eq_true,beq_iff_eq] using ok :
    w = (pos,value) ∧ CacheBuild.room (emit src (ws.take k)) value pos (ws.drop (k+1)) [] = true)
  obtain ⟨bound,elem⟩ := List.mem_zipIdx' m
  refine ⟨ws.take k,ws.drop (k+1),?_,room⟩
  simpa only [List.drop_eq_getElem_cons bound,← elem] using (List.take_append_drop k ws).symm

/-- At the nominated storage, all active reads can retain their staged values
    exactly when they agree with the source on their overlap. -/
theorem current_grant_iff (src stage : ByteArray) (fixed live : List Area) (a : Area) (fill : UInt8) :
    (∀ j : Fin a.len, live.any (·.covers ⟨a.pos+j,1⟩) →
      (PathFitting.prescribed src stage fixed live a fill)[j.val]? = some (stage[a.pos+j]?.getD 0)) ↔
    ∀ j : Fin a.len, fixed.any (·.covers ⟨a.pos+j,1⟩) → live.any (·.covers ⟨a.pos+j,1⟩) →
      src[a.pos+j]?.getD 0 = stage[a.pos+j]?.getD 0 := by
  constructor
  · intro h j f l
    simpa only [PathFitting.prescribed_at,f,ite_true,Option.some.injEq] using h j l
  · intro h j l
    by_cases f : fixed.any (·.covers ⟨a.pos+j,1⟩) <;> simp [f,l,h j]

def main (args : List String) : IO Unit := do
 let [input,request,policy] := args | throw (IO.userError "original, requested pathname, expected fill byte")
 let name := request.toUTF8
 let src ← IO.FS.readBinFile input
 let some o := Removal.original? src | throw (IO.userError "no original")
 let some l := VersionOwners.Runtime.route src | throw (IO.userError "no source layout")
 let some idx := (NeededRead.values (Selection.runpath.rows o.rows) 29).getLast? | throw (IO.userError "no path")
 let some old := Indirect.spelling (l.pool.bytes src) idx | throw (IO.userError "no source spelling")
 let pos := l.pool.pos+idx
 let a : Area := ⟨pos,old.size⟩
 let some held := Removal.subscribers? src o.root o.rows [a] | throw (IO.userError "no source subscriptions")
 let notes ← IO.ofExcept ((Editor.ResolutionNote.carrierAreas src.size).run.run src)
 let fill ← match policy with
   | "held" | "0" => pure (0 : UInt8)
   | "88" => pure 88
   | _ => throw (IO.userError "expected 0, 88, or held")
 let body := PathFitting.prescribed src src (if policy == "held" then held ++ notes else []) [] a fill
 let slot := PathFitting.acquire? src o 29 name
 let fit := slot.all fun s => visits src s.writes pos body
 let mut somePaid := false
 let mut windows := true
 for how in [Binding.inPlace,.relocated,.fitting] do
   let some i := input? src [name] how .runpath | continue
   let license := do
     let ss ← i.protection?
     guard (ss.all (·.stop ≤ src.size) && preserves src ss i.writes)
     return Removal.licensed i.bound i.raw (← i.bound.support? i.after i.raw false)
   let window := visits src i.writes pos body
   IO.println s!"input moved={how == .relocated} capacity={license == some true} prescribed={window}"
   somePaid := somePaid || license == some true
   windows := windows && window
 unless fit && somePaid && windows && changesPath? src name false == some true do
   throw (IO.userError "original does not supply this window for every alternative")
 IO.println s!"old word {idx}, original position {pos}, eligible original window {body.size} bytes"
