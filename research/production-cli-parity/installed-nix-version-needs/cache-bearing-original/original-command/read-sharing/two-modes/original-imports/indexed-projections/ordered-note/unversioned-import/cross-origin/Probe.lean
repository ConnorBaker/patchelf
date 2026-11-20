import CrossAcquire
open Patchelf Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases
open Patchelf.Research Soname CacheRoles NameWalk RuntimePathStop
private def stat (e : Except String α) := match e with | .ok _ => "ok" | .error s => s
def investigate (src : ByteArray) : Except String (List String) := do
  let pe ← (parse src).mapError (fun _ => "parse")
  let some a := sourceReady src pe.elf | throw "missing erasure"
  let v := a.old
  let u := a.v
  let w := a.x.val
  let ⟨fmt⟩ ← demand (u.format=v.format) "format"
  let os ← phtWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both
  let ns ← CacheRoles.worlds src w u
  let mut result := [s!"cross={stat (crossSource a)} linked={stat (crossLinkedLists src w v u fmt)}"]
  for (o,n) in os.zip ns do
    let old := o.2.1
    let new := n.2.1
    for (i,j) in o.2.2.zip n.2.2 do
      let some e := (v.dynamicExtents src i)[0]? | throw "no extent"
      let rows ← v.activeRuntimeRows src e.pos e.len (some old)
      let counts ← v.runtimeNameCounts64 src old rows
      let addr ← dynamicValue rows 6 "sym" "sym"
      let pool ← dynamicValue rows 5 "pool" "pool"
      let len ← dynamicValue rows 10 "len" "len"
      let ro := crossRole src w a.valid v u old new i j fmt
      let act := crossActive src w v u old new e.pos e.len fmt
      let cnt := crossCountsResource src w v u old new rows fmt
      let sym := crossSymbolSource src w v u old new addr counts pool len fmt
      result := result ++ [s!"page={o.1} role={i}/{j} cross={stat ro} active={stat act} count={stat cnt} names={stat sym} bounds={repr (bounds counts)}"]
      if !sym.isOk then
        for k in (bounds counts).filterMap id do
          let width := k*v.format.symbol.size
          result := result ++ [s!"sym va={addr} size={width} old={stat (v.runtimeOrigin (some old) src addr width)} new={stat (u.runtimeOrigin (some new) src addr width)} raw={stat (v.runtimeBytes (some old) src addr width)}"]
  return result
def main (args : List String) : IO Unit := do
  let x ← IO.FS.readBinFile args.head!
  match investigate x with
  | .ok rows => rows.forM IO.println
  | .error why => throw (IO.userError why)
