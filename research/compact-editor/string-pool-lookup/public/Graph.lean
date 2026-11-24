import Audit
import Lean.Util.FoldConsts

open Lean in
private def anonymize : Expr → Expr
  | .forallE _ a b i => .forallE .anonymous (anonymize a) (anonymize b) i
  | .lam _ a b i => .lam .anonymous (anonymize a) (anonymize b) i
  | .letE _ a b c i => .letE .anonymous (anonymize a) (anonymize b) (anonymize c) i
  | .app a b => .app (anonymize a) (anonymize b)
  | .proj n i a => .proj n i (anonymize a)
  | .mdata m a => .mdata m (anonymize a)
  | x => x

open Lean in
run_meta do
  let dir ← IO.FS.realPath (← IO.getEnv "POOL_GRAPH").get!
  let owned := ((← IO.getEnv "POOL_MODULES").get!.splitOn ",").toArray
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending := [`main, `mainBytes, `Editor.Dynamic.observe, `Editor.Dynamic.edit,
      `Resident.certifiedWrites, `Resident.sourceFile, `Fit.qualify, `Resident.prediction]
  let extra ← IO.FS.readFile (dir / "roots")
  pending := pending ++ (extra.splitOn "\n").filterMap fun x => if x.isEmpty then none else some x.toName
  let mut uses : Array String := #[]
  let mut state : Array String := #[]
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | continue
    unless owned.contains (env.header.moduleNames[idx]!.toString) do continue
    let c ← Lean.getConstInfo n
    let val := match c with
      | .defnInfo d => some d.value
      | .opaqueInfo o => some o.value
      | _ => none
    let file := dir / (n.toString.replace "/" "%2F")
    let deps := c.type.getUsedConstants ++ ((val.map Expr.getUsedConstants).getD #[])
    if deps.contains `Editor.StringPool.lookup then uses := uses.push n.toString
    let terminal := n == `Editor.StringPool.lookup
    state := state.push (n.toString ++ (if terminal then " [lookup]" else ""))
    let pretty := fun (e : Expr) => (repr (if n == `Editor.StringPool.lookup.match_1 then anonymize e else e)).pretty
    IO.FS.writeFile file (pretty c.type ++ (if terminal then "" else match val with
      | none => ""
      | some v => "\n" ++ pretty v))
    unless terminal do pending := deps.toList ++ pending
  IO.FS.writeFile (dir / "edges") ("\n".intercalate (uses.qsort (· < ·)).toList)
  IO.FS.writeFile (dir / "nodes") ("\n".intercalate (state.qsort (· < ·)).toList)
