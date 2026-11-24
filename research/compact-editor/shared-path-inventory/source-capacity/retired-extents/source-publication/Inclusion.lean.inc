theorem source_inclusion (src text) {p : Released.Publication src text}
    (prior : Earlier.publication src text = some p) : Released.publication src text = some p := by
  unfold Earlier.publication at prior
  unfold Released.publication
  cases hc : construct src (setSearchPath false text.toUTF8) with
  | none => simp [hc,bind,Option.bind] at prior
  | some plan =>
    cases hn : named src plan.writes plan.areas text.toUTF8 with
    | none => simp [hc,hn,bind,Option.bind] at prior
    | some premise =>
      cases hr : Wheel.acquire (pathNames? src true) with
      | none => simp [hc,hn,hr,bind,Option.bind] at prior
      | some entry =>
        obtain ⟨_ | roles,olds⟩ := entry
        · simp [hc,hn,hr,bind,Option.bind] at prior
        cases roles with
        | nil => simp [hc,hn,hr,bind,Option.bind] at prior
        | cons a rest =>
          obtain ⟨t,old⟩ := a
          by_cases tag : t = 15
          · subst t
            cases rest
            · simpa [hc,hn,hr,bind,Option.bind,Released.count,List.lookup,List.filterMap,verified] using prior
            · simp [hc,hn,hr,bind,Option.bind] at prior
          · simp [hc,hn,hr,tag,bind,Option.bind] at prior
