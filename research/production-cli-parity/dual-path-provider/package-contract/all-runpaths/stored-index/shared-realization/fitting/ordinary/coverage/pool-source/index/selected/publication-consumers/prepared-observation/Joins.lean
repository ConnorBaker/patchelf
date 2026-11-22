import Lean
open Lean Meta Elab Tactic

private def side (g : Expr) : MetaM (Expr × Expr × Expr) := do
  let g ← instantiateMVars g
  let some (_,l,r) := g.eq? | throwError "expected equality"
  let last := r.getAppArgs
  unless r.getAppFn.isConstOf ``Except.map && last.size ≥ 2 do
    throwError "expected Except.map"
  return (l.consumeMData.headBeta.consumeMData,last[last.size-1]!.consumeMData.headBeta.consumeMData,r.appFn!)

private partial def related (f l r : Expr) : MetaM Expr := do
  let lty ← whnf (← inferType l)
  match lty with
  | .forallE n t _ _ => withLocalDeclD n t fun x => do
      mkForallFVars #[x] (← related f (mkApp l x) (mkApp r x))
  | _ => mkEq l (mkApp f r)

/-- Factor the corresponding continuation bindings produced by the do elaborator. -/
elab "splitJoin" : tactic => withMainContext do
  let goal ← getMainGoal
  let (l,r,f) ← side (← goal.getType)
  let (.letE ln lt lv lb _,.letE rn rt rv rb _) := (l,r) | throwError "no paired lets"
  if ← isDefEq lt rt then
    unless ← isDefEq lv rv do throwError "unchanged lets have differing bodies"
    let fresh ← mkFreshExprSyntheticOpaqueMVar (← mkEq (lb.instantiate1 lv) (mkApp f (rb.instantiate1 rv)))
    goal.assign fresh
    replaceMainGoal [fresh.mvarId!]
  else
    let hval ← mkFreshExprSyntheticOpaqueMVar (← related f lv rv)
    let use ← withLocalDeclD ln lt fun x => withLocalDeclD rn rt fun y => do
      withLocalDeclD `previous (← related f x y) fun h => do
        let child ← mkFreshExprSyntheticOpaqueMVar (← mkForallFVars #[x,y,h]
          (← mkEq (lb.instantiate1 x) (mkApp f (rb.instantiate1 y))))
        return child
    goal.assign (mkApp3 use lv rv hval)
    replaceMainGoal [hval.mvarId!,use.mvarId!]

elab "atBind" : tactic => withMainContext do
  let (l,_,_) ← side (← (← getMainGoal).getType)
  unless l.getAppFn.isConstOf ``Bind.bind do throwError "not bind"
elab "atIf" : tactic => withMainContext do
  let (l,_,_) ← side (← (← getMainGoal).getType)
  unless l.getAppFn.isConstOf ``ite do throwError "not ite"
elab "atPrevious" : tactic => withMainContext do
  let (l,_,_) ← side (← (← getMainGoal).getType)
  unless l.getAppFn.isFVar do throwError "not previous"
  let goal ← getMainGoal
  let target ← goal.getType
  for decl in (← getLCtx) do
    let as := l.getAppArgs
    let mut ty := decl.type
    for x in as do
      if let .forallE _ _ body _ := ty then ty := body.instantiate1 x
    if let some (_,hl,_) := ty.eq? then
      if hl.getAppFn == l.getAppFn && (← isDefEq ty target) then
        goal.assign (mkAppN decl.toExpr as)
        replaceMainGoal []
        return
  throwError "missing continuation relation"
elab "caseDiscr" : tactic => withMainContext do
  let g ← getMainGoal
  let (l,r,f) ← side (← g.getType)
  let .const name _ := l.getAppFn | throwError "not const"
  let some mi ← getMatcherInfo? name | throwError "not a matcher"
  if let .reduced l' ← reduceMatcher? l then
    let r' ← match ← reduceMatcher? r with | .reduced v => pure v | _ => pure r
    let new ← g.change (← mkEq l' (mkApp f r'))
    replaceMainGoal [new]
  else
    let mut disc := l.getAppArgs[mi.getFirstDiscrPos]!
    if let .const n _ := disc.getAppFn then
      if let .ctorInfo _ ← getConstInfo n then
        if let .stuck stuck ← reduceMatcher? l then
          if let .const rn _ := stuck.getAppFn then
            if let .recInfo info ← getConstInfo rn then
              disc := stuck.getAppArgs[info.getMajorIdx]!
        if let .const n _ := disc.getAppFn then
          if let .ctorInfo _ ← getConstInfo n then
            throwError "stuck below constructor"
    let (xs,g) ← g.generalize #[{expr:=disc}]
    replaceMainGoal ((← g.cases xs[0]!).toList.map (·.mvarId))
