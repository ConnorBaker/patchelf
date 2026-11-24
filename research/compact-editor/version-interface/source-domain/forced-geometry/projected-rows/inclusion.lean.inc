  have seen : (wordsIn f (Fit.projected src puts a)).toOption = some ((xs.modify i step) ++ [(0,term)]) := by
    rw [← Fit.window src puts a bounds,finalTable,change]
    rfl
  have cell : tagPos = a.pos+i*(2*f.width) := place.trans (congrArg (a.pos+·) start)
  return ⟨result,by
    unfold ForcedGeometry.certify
    dsimp only [a,b,xs,i,was,now,new,puts,step] at *
    have lenTag : ((format src).encode newTag (format src).width).size = (format src).width := Editor.Dynamic.encode_size ..
    have room' : a.stop ≤ src.size ∧ tagPos+(format src).width ≤ src.size ∧ poolPos+raw.size ≤ src.size :=
      ⟨bounds,(by simpa only [new,lenTag] using bp),bq⟩
    apply use (get hd)
    apply use (get ho)
    apply use (get hw)
    apply use (get (okOfSome stop))
    apply use (cond _ ⟨inside,cell,live⟩)
    apply use (cond _ room')
    apply use (cond _ seen)
    apply use (get hp)
    apply use (get hl)
    apply use (cond _ ⟨ptr,len⟩)
    apply use (get hload)
    apply use (cond _ ⟨free,free',ownerTrace,loadTrace⟩)
    rfl⟩

theorem forget (src : ByteArray) (p t q : Nat) (b : ByteArray) :
    (certified src p t q b).map Subtype.val = certify src p t q b := by
  simp only [certified,certify,Option.bind_eq_bind,Option.map_bind,Option.pure_def,Option.map_some,Function.comp_def]

theorem retained {src p t q b previous} (ok : certify src p t q b = some previous) :
    ForcedGeometry.certify src p t q b = some previous := by
  have h := (forget src p t q b).trans ok
  cases saved : certified src p t q b with
  | none => simp [saved] at h
  | some v =>
    simp [saved] at h
    exact h ▸ v.property

end PriorGeometry
