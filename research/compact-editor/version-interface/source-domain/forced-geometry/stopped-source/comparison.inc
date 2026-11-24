private theorem verifiedBind {p q : Prop} [Decidable p] [Decidable q]
    {f : PLift p → Option α} {g : PLift q → Option α} (eq : p ↔ q)
    (same : ∀ hp hq, f ⟨hp⟩ = g ⟨hq⟩) : (verified p).bind f = (verified q).bind g := by
  by_cases hp : p
  · simpa [verified,hp,eq.mp hp] using same hp (eq.mp hp)
  · simp [verified,hp,mt eq.mpr hp]

theorem equivalent (src : ByteArray) (tagPos newTag poolPos : Nat) (raw : ByteArray) :
    oldCertify src tagPos newTag poolPos raw = certify src tagPos newTag poolPos raw := by
  unfold oldCertify certify
  apply Option.bind_congr
  intro tabs ht
  rcases tabs with ⟨tabs,hd⟩
  apply Option.bind_congr
  rintro ⟨⟨f,dyn,str⟩,ho⟩ _
  apply Option.bind_congr
  rintro ⟨ws,hw⟩ _
  have bindAt {α β} (o : Option α) (f : α → Option β) : o.bind f = o.attach.bind (f ·.1) := by cases o <;> rfl
  change ws.getLast?.bind _ = _
  rw [bindAt ws.getLast?]
  apply Option.bind_congr
  rintro ⟨⟨tag,term⟩,last⟩ _
  obtain ⟨room,live,cells,stop⟩ := wordsIn_rows f _ ws hw _ last
  have yes : ∀ j ∈ List.range ws.dropLast.length,
        (cellAt f (dyn.file.bytes src) j).toOption = ws.dropLast[j]? := by
      intro j hj
      rw [cells j (List.mem_range.mp hj),List.getElem?_eq_getElem (List.mem_range.mp hj)]; rfl
  apply Option.bind_congr
  rintro ⟨inside⟩ _
  apply verifiedBind (by simp only [room,and_true])
  intro _ _
  apply verifiedBind (by
    constructor
    · rintro ⟨_,nonzero,_,_,wire⟩; exact ⟨nonzero,wire⟩
    · rintro ⟨nonzero,wire⟩; exact ⟨live,nonzero,yes,by rw [stop];rfl,wire⟩)
  intro _ _
  rfl

-- Next caller

theorem samecertify : oldcertify src req tag = certify src req tag := by
  unfold oldcertify certify
  apply Option.bind_congr
  intro s _
  split <;> simp_all only [ForcedGeometry.equivalent]

-- Next caller

theorem samefirst (src : ByteArray) (file old new path : String) : oldfirst src file old new path = first src file old new path := by
  unfold oldfirst first
  rw [FitPath.samecertify]
  apply Option.bind_congr
  intro w _
  apply Option.bind_congr
  rintro ⟨o,h⟩ _
  cases o with
  | none => rfl
  | some ns =>
    dsimp only
    split <;> split <;> simp_all <;> subst_vars <;> rfl

-- Next caller

theorem sameconstruct (src : ByteArray) (file old new path : String) : oldconstruct src file old new path = construct src file old new path := by
  simp only [oldconstruct,construct,Wheel.samefirst]
