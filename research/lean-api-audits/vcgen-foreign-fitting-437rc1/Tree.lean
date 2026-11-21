import Selected
open Lean
private partial def names (e : Expr) : List Name :=
  match e with
  | .letE n t v b _ => n :: (names t ++ names v ++ names b)
  | .lam _ t b _ | .forallE _ t b _ | .app t b => names t ++ names b
  | .mdata _ t | .proj _ _ t => names t
  | _ => []
run_cmd
  for n in [`cachePublication,`cacheRemovalPublication,`foreignWith,`publishPathOrNeeded] do
    let some info := (← getEnv).find? n | throwError "missing"
    let some body := info.value? | throwError "no body"
    logInfo m!"{n}: {names body}"
