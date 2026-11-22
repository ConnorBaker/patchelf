import Joint
open Patchelf Elf ClassView StoredNeeded JointIndex

private def expected : Names := ("libboth.so:x".toUTF8,"libother.so:x".toUTF8)
private def options : List Names := [("libboth.so".toUTF8,expected.1),("libother.so".toUTF8,expected.2)]

def inspect (src : ByteArray) : Except String String := do
  let (((f,(s,rt,sh)::_),_),_) ← (selectWith (fun s r t => (s,r,t)) src.size).run src
    | throw "missing selected dependency field"
  let v ← view src
  let dyn ← v.section src ".dynamic"
  let (rows,_) ← (dynamicRows f dyn.file.pos (dyn.file.len/f.dynamic.size)).run src
  let some (_,p) := rows.find? (·.1 == 29) | throw "missing RUNPATH"
  let n := index f (s.word.bytes src)
  let old := index f (p.bytes src)
  let path := {s with word := p}
  let goals := #[expected.1,expected.2]
  let permission := fun (pos : Span) i =>
    decide (Licensed src [(pos,encode f pos.len i)] [⟨pos.pos,1⟩])
  let choose := fun permit => PathIndex.choose (pair path old) {} (front path old) goals permit
  let code := fun (out : ByteArray) (w : Span) => index f (w.bytes out)
  let raw := choose (fun _ => true)
  let assigned ← assignPathIndices f src {} (pair path old) p old (fun _ => true)
    [] [⟨p.pos,1⟩] goals permission
  let needed := (set src options).toOption.map (fun x => code x.val s.word)
  let fixed := (setFramed src options [⟨s.word.pos,1⟩]).toOption.map (fun x => code x.val s.word)
  let actual := (chooseWord src options f s).toOption.map (fun x => index f x.val.2)
  let gates := choose (permission p)
  let single := fun (pool : StringTable) (w : ByteArray) =>
    (List.range pool.bytes.size).find? (fun i => decide (pool.lookup i=some w))
  let names := fun i => (s.names i).map (fun (r,l) => (String.fromUTF8! r,String.fromUTF8! l))
  return s!"pools={rt.pos}/{rt.len} {sh.pos}/{sh.len}; fields={p.pos}:{old} {s.word.pos}:{n}; read={repr (names old)} {repr (names n)}; first={repr (single s.runtime expected.1)} {repr (single s.linked expected.2)}; choice={repr raw} {repr actual} {repr needed}; protected={repr gates} {repr (assigned.map fun (out,_) => code out p)} {repr fixed}"

def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    IO.println s!"{System.FilePath.mk file |>.fileName}: {← IO.ofExcept (inspect src)}"
