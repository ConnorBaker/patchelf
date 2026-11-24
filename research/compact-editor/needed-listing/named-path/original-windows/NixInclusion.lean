import Admission
open Editor Header Dynamic Wheel FileReading Comparison
open private Image Image.strtab Image.active Image.dynamic Row.tag Row.value stringTag image readPath from Editor.Dynamic
namespace Comparison

theorem fitting_includes (src raw : ByteArray) (i : Nat) (g : Image) (ns : Names) (path : ByteArray)
    (room : i+raw.size ≤ src.size) (free : directoryFree src i raw.size = true)
    (fresh : image (emit src [(i,raw)]) = .ok (Fit.Local.inFile g (emit src [(i,raw)]))) :
    (PriorNix.fittingNames src raw i g ns path room free fresh).isSome →
    (FitPath.fittingNames src raw i g ns path room free fresh).isSome := by
  unfold PriorNix.fittingNames
  apply getBind; rintro ⟨tab,rows⟩ _
  apply getBind; rintro ⟨sh,nd⟩ _
  apply getBind; rintro ⟨d,hd⟩ _
  apply getBind; rintro ⟨t,ht⟩ _
  apply getBind; rintro ⟨de,te,hb,db,sb,data,align,kept⟩ _
  apply getBind; rintro ⟨rs,scan⟩ _
  apply getBind; rintro ⟨ends,seen,roles⟩ _ _
  subst d t
  let ws : Writes := [(i,raw)]
  let out := emit src ws
  have headRoom : 64 ≤ i := of_decide_eq_true (Bool.and_eq_true_iff.mp free).1
  have fixed : preserves src [⟨0,64⟩] ws = true := by
    simp [ws,preserves,Area.stop]; left; change min (i+raw.size) 64 ≤ max i 0; omega
  have bound : ∀ w ∈ ws, w.1+w.2.size ≤ src.size := by simpa [ws] using room
  have same a (ha : a ∈ [sh.file,(Image.dynamic g).file]) (hb : a.stop ≤ src.size) :
      a.bytes out = a.bytes src := OldStorage.emit_keeps src ws _ a kept ha hb
  have names := same _ (by simp) hb
  have gd := (Fit.window src ws sh.file hb).symm.trans names
  have dd := (Fit.window src ws (Image.dynamic g).file db).symm.trans (same _ (by simp) db)
  obtain ⟨a,b,c,base,width,orig,edit⟩ := splitWrite src raw i room
  have framed : directoryFree (a++b++c) a.size b.size := by simpa only [orig,base,width] using free
  have sameRows := Section.rows_frame a b raw c width.symm framed false
  rw [orig,edit,rows] at sameRows
  have hdr := OldStorage.emit_keeps src ws [⟨0,64⟩] ⟨0,64⟩ fixed (by simp) (by dsimp [Area.stop];omega)
  change out.extract 0 64 = src.extract 0 64 at hdr
  change Section.rows out false = .ok tab at sameRows
  have stages : (do Header.check (src.extract 0 64); table out (src.extract 0 64) false) = .ok tab := by simpa only [Section.rows,hdr] using sameRows
  obtain ⟨ok,shRead⟩ : Header.check (src.extract 0 64) = .ok () ∧ table out (src.extract 0 64) false = .ok tab := by
    cases h : Header.check (src.extract 0 64) <;> simp_all [bind,Except.bind]
  obtain ⟨v,result,dyn,str,pool,words⟩ := project_complete bound (by omega) fixed ok shRead nd hb (gd ▸ hd) (gd ▸ ht)
    data db sb rfl ends align (dd ▸ scan)
  unfold FitPath.fittingNames
  apply useBindS result
  apply useBindS (verified_true _ ⟨dyn,str,by simpa [pool,words] using seen⟩)
  apply useBindS (verified_true _ (by simpa [pool] using roles))
  rfl
end Comparison
