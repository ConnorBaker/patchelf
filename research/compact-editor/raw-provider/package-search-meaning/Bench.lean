import SearchPlan
import Editor.ResolutionCache

open Editor PackageSearch

def reply (src : ByteArray) (log : ByteArray → IO Unit) : Request → IO Bool
  | .eligible f => SearchPath.provider src f (some log)
  | .deferred d => ResolutionSearch.searchHint d
  | .readable f => ResolutionSearch.readableFile f
  | .trace msg => do log msg; return true

private def sameCache : Except String ByteArray → Except String ByteArray → Bool
  | .ok left, .ok right => left == right
  | .error left, .error right => left == right
  | _, _ => false

def checkPackage (file : String) := do
  let src ← IO.FS.readBinFile file
  let some names ← IO.ofExcept (Dynamic.namedNames? src) | throw (IO.userError "missing .dynamic")
  let libs := names.filterMap fun (r : Nat × ByteArray) => if r.1 == 1 then some r.2 else none
  let pairs : List (Nat × ByteArray) := names
  let path := ((pairs.findRev? (fun (x : Nat × ByteArray) => x.1 == 29)).orElse (fun _ => pairs.findRev? (fun (x : Nat × ByteArray) => x.1 == 15))).map Prod.snd |>.getD .empty
  let logs ← IO.mkRef #[]
  let log := fun b => logs.modify (·.push b)
  let shrink0 ← SearchPath.shrink (fun f => SearchPath.provider src f (some log)) path libs [] (some log)
  let l0 ← logs.get
  logs.set #[]
  let shrink1 ← (PackageSearch.shrink path libs [] true).run (reply src log)
  let l1 ← logs.get
  unless shrink0 == shrink1 && l0 == l1 do throw (IO.userError "SHRINK differs")
  logs.set #[]
  let cache0 ← ResolutionSearch.descriptor names (some log)
  let l2 ← logs.get
  logs.set #[]
  let cache1 ← (build names true).run (reply src log)
  let l3 ← logs.get
  unless sameCache cache0 cache1 && l2 == l3 do throw (IO.userError "BUILD differs")
  IO.println s!"{file}\tneeded {libs.length}\tcomponents {(SearchPath.components path true).length}\tSHRINK {shrink0.size} bytes/{l0.size} debug\tBUILD {cache0.toOption.map ByteArray.size}/{l2.size} debug"

def checkFresh (original shrunk cached : String) : IO Unit := do
  let src ← IO.FS.readBinFile original
  let some ns ← IO.ofExcept (Dynamic.namedNames? src) | throw (IO.userError "no named table")
  let some path ← IO.ofExcept (Dynamic.printPath? src) | throw (IO.userError "no path")
  let libs := ns.filterMap fun (tag,name) => if tag == 1 then some name else none
  let reply := reply src (fun _ => pure ())
  let p ← (PackageSearch.shrink path libs [] false).run reply
  let c ← IO.ofExcept (← (build ns false).run reply)
  let x ← IO.FS.readBinFile shrunk
  let y ← IO.FS.readBinFile cached
  unless (← IO.ofExcept (Dynamic.printPath? x)) == some p do throw (IO.userError "fresh named path")
  unless (← IO.ofExcept (ResolutionNote.inspect y)) == ⟨some (some c),[c]⟩ do throw (IO.userError "named/mapped cache")
  IO.println s!"fresh path {p.size} bytes, named/mapped descriptor {c.size} bytes"

def main (args : List String) : IO Unit := do
  match args with
  | ["fresh",src,path,cache] => checkFresh src path cache
  | ["bench", kind, impl, ds, ns, rs] =>
    let count := ds.toNat!
    let names := List.replicate ns.toNat! "not-present".toUTF8
    let path := (List.replicate count "/dir").intersperse ":" |>.foldl (· ++ ·) "" |>.toUTF8
    let tags := (29,path) :: names.map (1,·)
    let no := fun (_ : ByteArray) => (pure false : IO Bool)
    let noneFound := fun (_ : Request) => (pure false : IO Bool)
    let mut n := 0
    let start ← IO.monoNanosNow
    for _ in [:rs.toNat!] do
      if kind == "shrink" then
        let res ← if impl == "old" then SearchPath.shrink no path names []
            else (PackageSearch.shrink path names [] false).run noneFound
        n := n + res.size
      else
        let res ← if impl == "old" then ResolutionSearch.resolve no no tags
            else (build tags false).run noneFound
        n := n + ((res.toOption.map ByteArray.size).getD 0)
    IO.println s!"{kind}/{impl} {count}x{names.length}: total ns {(← IO.monoNanosNow)-start}, result {n}"
  | fs => fs.forM checkPackage
