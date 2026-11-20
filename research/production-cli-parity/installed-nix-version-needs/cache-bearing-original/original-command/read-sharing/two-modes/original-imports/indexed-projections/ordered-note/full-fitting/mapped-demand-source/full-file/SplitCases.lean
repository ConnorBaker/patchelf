import CallbackFittingPool
import OldQualify
import ShiftedRole
open Patchelf.Elf ClassView MappedRequirements MappedPathSet StoredNeeded CacheRoles CacheFitImage.TwoMode ResolutionCache.Phases
private def run (src text : ByteArray) (force : Bool) : Except String (List (Nat × Nat × Nat × Nat)) := do
  let .ok pe := parse src | throw "original parse"
  let body := (FileTrailer.split src pe.elf).body
  let some a := sourceReady body pe.elf | throw "body cache"
  let some b := sourceReady src pe.elf | throw "full cache"
  unless a.x.val == b.x.val do throw "different cache schedule"
  let small := emit body a.x.val
  let large := emit src b.x.val
  let .ok mid := parse small | throw "fitting parse"
  let plan ← OriginalComparison.qualify {forceRpath:=force} small text mid.elf
  let ws := plan.words++b.x.val
  let some orig ← pathNameSource src | throw "original roles"
  let some s ← pathNameSource small | throw "small roles"
  let some p ← pathNameSource large | throw "full roles"
  let validate : Licensed small plan.words [] := ⟨plan.license.1,by simp⟩
  let ⟨valid⟩ ← Patchelf.Research.Soname.demand (Licensed src ws []) "joined license"
  let mut seen := []
  unless s.worlds.length == p.worlds.length do throw "world count"
  for (o,(w,u)) in orig.worlds.zip (s.worlds.zip p.worlds) do
    unless o.1==w.1 && o.2.length==w.2.length && w.1==u.1 && w.2.length==u.2.length do throw "role count"
    for (old,(r,t)) in o.2.zip (w.2.zip u.2) do
      let l ← runtimeRead small plan.words validate s.view r.layers r.phtOrigin r.rows.size
      let h ← runtimeRead src ws valid p.view t.layers t.phtOrigin t.rows.size
      let n ← poolTag l.rows 10
      let k ← poolTag h.rows 10
      let va ← poolTag l.rows 5
      let addr ← poolTag h.rows 5
      let some i := pageOrigin r.layers ⟨va,n⟩ | throw "nonaffine body"
      let some j := pageOrigin t.layers ⟨addr,k⟩ | throw "nonaffine full"
      unless n==k && i==j && i+n≤body.size do throw "outside shared source prefix"
      unless l.pool.data==h.pool.data do throw "role pool result"
      let base ← dynamicValue r.rows 5 "duplicate" "missing"
      let smallPool ← s.view.runtimeOrigin (some r.layers) small base r.pool.size
      let actual ← demandRows s.view small r.layers r.rows r.pool
      let enrolled := actual.flatMap fun e => versionNameSpans smallPool e.providerIndex e.provider e.occurrences
      let target := {t with extent:=h.extent,rows:=h.rows,pool:=h.pool,strings:=h.refs}
      let base ← dynamicValue old.rows 0x6ffffffe "duplicate" "absent"
      let ds ← demandRows orig.view src old.layers old.rows old.pool
      let mut count := 0
      for e in ds do
        for z in e.reads do
          let _ ← FitRights.record src ws orig.view orig.view old target base base z.pos
        for (va,f) in (e.address,4)::(e.reads.tail.map fun z => (z.pos,8)) do
          let raw ← orig.view.runtimeBytes (some old.layers) src va 16
          let ix := orig.view.format.read raw f 4
          let some name := (StringTable.mk old.pool).lookup ix | throw "source name"
          let endPool : Span := ⟨j,k⟩
          let some fullName := (StringTable.mk (endPool.bytes src)).lookup ix | throw "full elected name"
          unless name.data == fullName.data do throw "different full source name at elected offset"
          let z := versionNameSpan endPool ix name
          unless decide (Licensed src b.x.val [z]) && z.pos+z.len ≤ small.size && enrolled.contains z do
            throw "missing independent NUL-inclusive source permission"
          count := count+1
      seen := (w.1,i,n,count)::seen
  return seen.reverse
def main (args : List String) : IO Unit := do
  let [i,r,m] := args | throw (IO.userError "input request mode")
  IO.println (repr (← IO.ofExcept (run (← IO.FS.readBinFile i) (← IO.FS.readBinFile r) (m=="forced"))))
