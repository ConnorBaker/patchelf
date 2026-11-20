import CrossAcquire
open Patchelf Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases
open Patchelf.Research Soname CacheRoles RuntimePathStop
private def status (e : Except String α) := match e with | .ok _ => "ok" | .error s => s
def nameRead (v : View) (ls : List LoadPages) (src : ByteArray) (addr width : Nat) := do
  let t ← v.runtimeBytes (some ls) src addr width
  let pool ← v.runtimeBytes (some ls) src 632 60
  StoredRunpath.names v.format t pool

def controls (src : ByteArray) : Except String (List String) := do
  let pe ← (parse src).mapError (fun _ => "parse")
  let some a := sourceReady src pe.elf | throw "erase"
  let v := a.old
  let u := a.v
  let ws := a.x.val
  let os ← phtWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both
  let ns ← CacheRoles.worlds src ws u
  let some o := os.head? | throw "no old"
  let some m := ns.head? | throw "no new"
  let cs : List (String × List LoadPages × List LoadPages × Nat × Nat) :=
    [("actual",o.2.1,m.2.1,560,0),("old-pool-absent",[],m.2.1,560,0),("new-pool-absent",o.2.1,[],560,0),
     ("end",o.2.1,m.2.1,2^64,0),("past-end",o.2.1,m.2.1,2^64+1,0),("unmapped-byte",o.2.1,m.2.1,2^40,1)]
  return cs.map fun (k,l,r,addr,width) =>
    s!"{k} oldTable={status (v.runtimeBytes (some l) src addr width)} newTable={status (u.runtimeBytes (some r) (emit src ws) addr width)} oldNames={status (nameRead v l src addr width)} newNames={status (nameRead u r (emit src ws) addr width)} cross={status (crossNames src ws v u l r v.format addr width 632 60)}"
def main (args : List String) : IO Unit := do
  match controls (← IO.FS.readBinFile args.head!) with
  | .ok rows => rows.forM IO.println
  | .error s => throw (IO.userError s)
