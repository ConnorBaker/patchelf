private def one (f : Format) (row : Nat) : Query ByteArray := .bytes ⟨row,f.stride true⟩ .done

private theorem batch (f : Format) (v : View) (k : List ByteArray → α)
    (rows : List Nat) (acc : List ByteArray) :
    let q := (List.mapM.loop (one f) rows acc) >>= (fun bs => Query.done (k bs))
    q.run v = k (acc.reverse ++ rows.map (fun r => v.area ⟨r,f.stride true⟩)) ∧
    q.spans v = rows.map (fun r => ⟨r,f.stride true⟩) := by
  induction rows generalizing acc with
  | nil => exact ⟨by simp [List.mapM.loop]; rfl,rfl⟩
  | cons r rs ih =>
    change ((Query.bind (List.mapM.loop (one f) rs ((v.area ⟨r,f.stride true⟩)::acc)) _).run v = _) ∧
      _ :: (Query.bind (List.mapM.loop (one f) rs ((v.area ⟨r,f.stride true⟩)::acc)) _).spans v = _
    obtain ⟨read,support⟩ := ih ((v.area ⟨r,f.stride true⟩)::acc)
    change (Query.bind (List.mapM.loop (one f) rs _) (fun bs => Query.done (k bs))).run v = _ at read
    change (Query.bind (List.mapM.loop (one f) rs _) (fun bs => Query.done (k bs))).spans v = _ at support
    exact ⟨by simpa [List.reverse_cons,List.append_assoc] using read,congrArg (_ :: ·) support⟩

theorem same (file : Vector UInt8 n) :
    elect file = Old.elect file ∧ ∀ i, metadata file i = Old.metadata file i := by
  cases h : Old.directory file with
  | none =>
    unfold Old.directory at h
    simp [covered,elect,Old.elect,metadata,Old.metadata,Old.directory,selection,Query.run,Query.spans,
      Area.bytes,Area.stop,h,Option.bind]
  | some data =>
    obtain ⟨f,rs⟩ := data
    have bat := batch f (View.source (bytes file)) (field n f) rs []
    simp only [List.reverse_nil,List.nil_append] at bat
    unfold Old.directory at h
    simp only [covered,elect,Old.elect,metadata,Old.metadata,Old.directory,selection,Query.run,Query.spans,
      View.area_source,Area.bytes,Area.stop,Nat.zero_add,h]
    let q := (List.mapM.loop (one f) rs []) >>= (fun bs => Query.done (field n f bs))
    have r : q.run (bytes file) = field n f (Old.records file f rs) := bat.1
    have p : q.spans (bytes file) = rs.map (fun r => ⟨r,f.stride true⟩) := bat.2
    refine ⟨r,?_⟩
    intro i
    change (Area.mk 0 64 :: q.spans (bytes file)).any _ = _
    rw [p]
    simp [List.any_map,Function.comp_def]; rfl

theorem sameEdit (file : Vector UInt8 n) (path : List UInt8) (keep : Request (Fin n) UInt8) :
    edit? file path keep = Old.edit? file path keep := by
  have eq (q : Request (Fin n) UInt8) : Framed file q ↔ Old.Framed file q := by
    unfold Old.Framed
    simp only [← (same file).2]
    rfl
  have dec (q : Request (Fin n) UInt8) : decide (Framed file q) = decide (Old.Framed file q) := by
    simp only [eq]
  simp only [edit?,Old.edit?,(same file).1,dec]

#print axioms same
#print axioms sameEdit

end ElfTheory.Interpreter
