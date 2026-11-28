private theorem fail {α} : (failure : Option α) = none := rfl

theorem numeric (src name : ByteArray) (o : Removal.Original src true) (pool : Entry)
    {idx pos : Nat} (loc : ExtendedLoad.Offer src o.root.programs idx pos (pool.file.len+name.size+1))
    (extra : List Area) : legacyBind? src name o pool loc extra = bind? src name o pool loc extra := by
  simp only [legacyBind?,bind?,backing?,Option.bind_eq_bind,Option.bind_assoc,Option.pure_def,Option.bind_some]
  repeat' apply Option.bind_congr; intro _ _
  cases hstep : (Dynamic.Named.cellAt o.root.f (o.root.named.file.bytes src) o.rows.length).toOption with
  | none =>
    simp [hstep, Option.bind_fun_none]
  | some row =>
    obtain ⟨k,term⟩ := row
    cases k with
    | succ k => simp [hstep, Option.bind_fun_none]
    | zero =>
      by_cases room : o.rows.length < (o.root.named.file.bytes src).size / (2*o.root.f.width)
      · simp only [hstep,Option.bind_some,room,decide_true,Bool.true_and,guard,ite_true,pure_bind]
        repeat' apply Option.bind_congr; intro _ _
        rename_i tail _ _ _ _ _ _ _ _ _ _ _ pair _ _ _
        let head := loc.writes ++ pair.1 ++ [o.root.f.putWord tail.val.base (o.root.f.rowOffset false)
          (max (pos+(pool.file.len+name.size+1)) tail.val.file.pos)]
        let metadata := head ++ pair.2
        let foreign := o.root.programs.toList.filterMap fun s => if [1,6].contains s.kind then none else some s.file
        let secs := o.root.sections.toList.filterMap fun s => if s.kind == 8 then none else some s.file
        by_cases hm : o.root.machine == 8 <;>
          by_cases keep : preserves src (secs++foreign) head <;>
          by_cases disjoint : (regions metadata ++ [o.root.named.file]).Pairwise (fun x y => !x.overlaps y) <;>
          by_cases bounded : (regions metadata).all (·.stop ≤ src.size) <;>
          dsimp only [metadata,head,foreign,secs] at keep disjoint bounded <;>
          simp only [hm,keep,disjoint,bounded,fail,
            Option.bind_fun_none, Option.bind_none, Option.bind_some, decide_true,decide_false,
            Bool.false_and,Bool.and_false,Bool.and_true,Bool.true_and, Bool.not_eq_true,
            ite_true,ite_false, Option.pure_def] <;> simp [Option.bind_fun_none]
      · simp [hstep,room,guard,Option.bind_fun_none,fail]
