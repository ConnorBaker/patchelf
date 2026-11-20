import VersionChainFrame
namespace ElfDenotation.PackageNeed
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SharedFormat Versions PackageVersions

/-- The existing GNU need-chain decoder. The semantic projection forgets row
coordinates and string indices, retaining ordered provider/version bindings. -/
abbrev capture := Versions.decode
def meaning (rows : List NeedRecord) := rows.map NeedRecord.meaning

def auxSpans (pool : Window) (a : AuxRecord) : List Range :=
  [(a.coordinate,16), (pool.offset+a.raw.name.val,a.label.val.length+1)]
def needSpans (pool : Window) (n : NeedRecord) : List Range :=
  (n.coordinate,16) :: (pool.offset+n.raw.file.val,n.filename.val.length+1) ::
    n.aux.flatMap (auxSpans pool)
def supports (pool : Window) (rows : List NeedRecord) := rows.flatMap (needSpans pool)
def permits (pool : Window) (rows : List NeedRecord) := PackageVersions.clear (supports pool rows)

private theorem aux_frame {s t : Buffer} {order : ByteOrder} {pool : Window} {p r : Nat}
    {a : AuxRecord} {n : Nat} (h : auxStep s order pool p r = .ok (a,n))
    (grows : s.size ≤ t.size)
    (bytes : ∀ span ∈ auxSpans pool a, VersionWindowReplay.BytesAgree s t span.1 span.2) :
    auxStep t order pool p r = .ok (a,n) := by
  unfold auxStep at h ⊢
  cases raw : auxDecl.read s order p with
  | error e => simp [raw,Bind.bind,Except.bind] at h
  | ok row =>
    have index : auxRef row .auxName = .ok row.2.2.2.1.val := rfl
    have next : auxRef row .nextAux = .ok row.2.2.2.2.1.val := rfl
    cases label : RoleCore.readText s pool.offset pool.size row.2.2.2.1.val with
    | error e => simp [raw,index,label,Bind.bind,Except.bind] at h
    | ok text =>
      simp [raw,index,next,label,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
      obtain ⟨rfl,rfl⟩ := h
      have b := bytes (p,16) (by simp [auxSpans])
      have trow := VersionWindowReplay.row_replay auxDecl _ raw grows b (Nat.le_refl _)
        (show p+16 ≤ p+16 from Nat.le_refl _)
      have ttext := text_frame (pool := pool) label grows (bytes (pool.offset+row.2.2.2.1.val,text.val.length+1) (by simp [auxSpans,AuxRecord.raw]))
      simp [trow,index,next,ttext,Bind.bind,Except.bind,Pure.pure,Except.pure]

private theorem need_frame {s t : Buffer} {order : ByteOrder} {pool : Window} {p r : Nat}
    {a : NeedRecord} {n : Nat} (h : needStep s order pool p r = .ok (a,n))
    (grows : s.size ≤ t.size)
    (bytes : ∀ span ∈ needSpans pool a, VersionWindowReplay.BytesAgree s t span.1 span.2) :
    needStep t order pool p r = .ok (a,n) := by
  unfold needStep at h ⊢
  cases raw : needDecl.read s order p with
  | error e => simp [raw,Bind.bind,Except.bind] at h
  | ok row =>
    have index : needRef row .filename = .ok row.2.2.1.val := rfl
    have first : needRef row .headAux = .ok row.2.2.2.1.val := rfl
    have next : needRef row .nextNeed = .ok row.2.2.2.2.1.val := rfl
    cases label : RoleCore.readText s pool.offset pool.size row.2.2.1.val with
    | error e => simp [raw,index,label,Bind.bind,Except.bind] at h
    | ok text =>
      simp only [raw,index,label,first,next,Bind.bind,Except.bind] at h
      split at h
      · cases h
      · next nz =>
        split at h
        · next pos =>
          cases aux : readAux s order pool (p+row.2.2.2.1.val) (r-row.2.2.2.1.val) with
          | error e => simp [aux] at h
          | ok children =>
            simp [aux,Pure.pure,Except.pure] at h
            obtain ⟨rfl,rfl⟩ := h
            have b := bytes (p,16) (by simp [needSpans])
            have trow := VersionWindowReplay.row_replay needDecl _ raw grows b (Nat.le_refl _)
              (show p+16 ≤ p+16 from Nat.le_refl _)
            have ttext := text_frame (pool := pool) label grows (bytes (pool.offset+row.2.2.1.val,text.val.length+1) (by simp [needSpans,NeedRecord.raw]))
            have taux : readAux t order pool (p+row.2.2.2.1.val) (r-row.2.2.2.1.val) = .ok children := by
              unfold readAux at aux ⊢
              rw [← SharedRelativeChain.need_adapter] at aux ⊢
              apply walk_frame _ _ aux
              intro _ _ child _ member seen
              apply aux_frame seen grows
              intro span listed
              exact bytes span (by simp only [needSpans,List.mem_cons,List.mem_flatMap]; exact Or.inr (Or.inr ⟨child,member,listed⟩))
            simp [trow,index,ttext,first,next,nz,pos,taux,Bind.bind,Except.bind,Pure.pure,Except.pure]
        · cases h

theorem replay {s t : Buffer} {order : ByteOrder} {pool area : Window} {count : Nat}
    {rows : List NeedRecord} {writes : List Range}
    (hit : capture s order pool area count = .ok rows)
    (safe : permits pool rows writes = true)
    (grows : s.size ≤ t.size)
    (frame : ∀ i, (∀ w ∈ writes, i < w.1 ∨ w.1+w.2 ≤ i) → t.byte i = s.byte i) :
    capture t order pool area count = .ok rows := by
  unfold capture Versions.decode at hit ⊢
  cases read : readNeeds s order pool area with
  | error e => simp [read,Bind.bind,Except.bind] at hit
  | ok xs =>
    simp only [read,Bind.bind,Except.bind] at hit
    by_cases ok : (decide (0 < count) && xs.length == count && countsAgree xs) = true
    · simp [require,ok,Pure.pure,Except.pure] at hit
      subst rows
      have rt : readNeeds t order pool area = .ok xs := by
        unfold readNeeds at read ⊢
        rw [← SharedRelativeChain.need_adapter] at read ⊢
        apply walk_frame _ _ read
        intro _ _ x _ listed seen
        apply need_frame seen grows
        intro span member
        exact cleared safe (List.mem_flatMap.mpr ⟨x,listed,member⟩) frame
      simp [rt,ok,require,Bind.bind,Except.bind,Pure.pure,Except.pure]
    · simp [require,ok] at hit
end ElfDenotation.PackageNeed
