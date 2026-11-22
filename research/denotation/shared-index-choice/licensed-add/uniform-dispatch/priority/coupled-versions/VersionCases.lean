import OriginalVersion
open Patchelf Elf ClassView MappedPathSet PathVersionNeeds
def runPair (src dst : ByteArray) : Except String String := do
  match hs : pathNameSource src, ht : pathNameSource dst with
  | .ok (some s), .ok (some t) =>
    if e : policies t = policies s then
      let ⟨_⟩ ← CoupledVersion.original t.view hs ht rfl e
      let some (_,r::_) := s.worlds.head? | throw "missing original world"
      let counts ← s.view.runtimeNameCounts64 src r.layers r.rows
      return s!"worlds={s.worlds.map (fun (k,rs) => (k,rs.length))} GNU={counts.gnuExports} PLTbound={counts.jmprel} uses={r.uses.size} symtab={r.rows.any (·.1 == 6)} backingEqual={src==dst} check={repr (PathVersionNeeds.check src s dst t)}"
    else throw "visible policy differs"
  | a,b => throw s!"a source election failed: {a.isOk} {b.isOk}"
def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "expected source and destination")
  let x ← IO.FS.readBinFile a
  let y ← IO.FS.readBinFile b
  IO.println (repr (runPair x y))
