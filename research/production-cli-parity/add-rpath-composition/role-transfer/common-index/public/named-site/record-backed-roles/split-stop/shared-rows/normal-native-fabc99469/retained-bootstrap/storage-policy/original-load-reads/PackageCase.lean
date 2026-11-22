import Anchored
open Patchelf Elf ClassView StoredNeeded PoolAppend EarlierRoot
namespace Recent
def worlds (v : View) (b : ByteArray) := activeWorlds v (fun i => v.format.field b v.format.program (v.phBase i)) .both
def run (src expected text : ByteArray) (roots : List Span) : Except String (List String) := do
  let q ← BootstrapPrefix.selected src text
  let os ← SymbolOwners.selections q.v src #[q.dyn,q.pool]
  let ws := q.words src os
  let out ← BootstrapPrefix.insert src text
  need (out==expected && (← q.realize src)==out && emit src ws==out) "exact actual writes disagree"
  need (decide (q.Sized src)) "payload bounds"
  let offer ← EarlierRoot.offer src text
  need (emit src offer.ws==out) "qualified actual output"
  let af ← view out
  let old ← worlds q.v src
  let new ← worlds af out
  let mut summary := [s!"words {ws.length} owners {os.length} plan VA {q.dyn.addr} off {q.dyn.file.pos} len {q.dyn.file.len} poolVA {q.pool.addr} totalPages {old.length}"]
  for ((pg,oldWorlds),(pg',newWorlds)) in old.zip new do
    need (pg==pg' && oldWorlds.length==newWorlds.length) "fresh world parties"
    for (((ls,o),(ls',o')),role) in (oldWorlds.zip newWorlds).zipIdx do
      need (o==o') "fresh PHT"
      for t in roots do
        let _ ← offer.retain pg role t
        let ht ← license q.v src ws ls t
        let a ← read q.v src ls t
        let b ← read af out ls' t
        need (ht && a==b) "historical DYNAMIC/pool changed"
        if pg==4096 then
          summary := summary ++ [s!"table VA {t.pos} cap {t.len} rows {a.1.size} poolVA {a.2.1} len {a.2.2.size}, original license {ht}, fresh agrees {a==b}"]
      for i in [0,1] do
        let a := q.dyn.addr+i
        let sp ← q.v.runtimeOrigin (some ls) src a 1
        let oldBytes ← q.v.runtimeBytes (some ls) src a 1
        let newBytes ← af.runtimeBytes (some ls') out a 1
        let permitted := decide (Licensed src ws [sp])
        need (permitted == (i==1) && permitted == (oldBytes==newBytes)) "new payload overlap"
        if pg==4096 then
          summary := summary++[s!"previously mapped VA {a} off {sp.pos}, byte {oldBytes[0]!} -> {newBytes[0]!}, original license {permitted}"]
  return summary
end Recent
def main (args : List String) : IO Unit := do
  let [i,o,n] := args | throw (IO.userError "source output repeatFlag")
  let rep := n=="repeat"
  let b ← IO.FS.readBinFile i
  let out ← IO.FS.readBinFile o
  let .ok v := view b | throw (IO.userError "view")
  let .ok dyn := v.section b ".dynamic" | throw (IO.userError ".dynamic")
  let .ok oV := view out | throw (IO.userError "out view")
  let .ok outD := oV.section out ".dynamic" | throw (IO.userError "out dyn")
  let hist : Span := ⟨0x3fe18, (if rep then 416 else dyn.file.len)⟩
  let roots := if rep then [hist,⟨dyn.addr,dyn.file.len⟩] else [hist]
  let text := (if rep then "$ORIGIN/../lib:$ORIGIN/plugins" else "$ORIGIN/../lib").toUTF8
  IO.println s!"active old={dyn.addr} size={dyn.file.len} new={outD.addr} size={outD.file.len}"
  match Recent.run b out text roots with
  | .error e => throw (IO.userError e)
  | .ok s => s.forM IO.println
