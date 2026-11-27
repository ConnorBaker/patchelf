import OriginalOrigins
import ElfTheory.ExtendedLoad
open Editor.Header OriginalOrigins ElfTheory

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    let .ok ((_,ps),(_,ss)) := readDirectory src | throw (IO.userError "ELF directory")
    let some dynamic := ss.find? (·.kind == 6) | throw (IO.userError "DYNAMIC")
    let some pool := ss[dynamic.info]? | throw (IO.userError "linked strings")
    let bytes := pool.file.bytes src ++ "/foo:/bar:/xxxxxxxxxxxxxxx".toUTF8.push 0
    let worlds := pageSizes.filter (compatible ps)
    unless worlds.all (fun q => ps.all (fun p => p.kind != 1 || p.file.len == 0 || p.file.len == p.extent ||
        p.info &&& 2 != 0 || (p.va+p.file.len)%q == 0)) do
      throw (IO.userError "non-writable partial file-to-BSS transition")
    let wide := worlds.foldl max 1
    let pos := (src.size+wide-1)/wide*wide
    let writes (i : Nat) : Coordinates.Request Nat UInt8 := bytes.data.toList.zipIdx.map fun (v,j) => (.inl (i+j),v)
    let admitted (i : Nat) := allowed ps src (writes i)
    let unseen (i : Nat) := (List.range bytes.size).all fun j => !visible ps (i+j)
    let memoryEnd := ps.foldl (fun n p => max n ((p.va+p.extent+wide-1)/wide*wide)) 0
    let ranges := fileReaders ps [⟨0,memoryEnd⟩]
    let points := [52,0x3000,65536,src.size-1,src.size,pos-1,pos,pos+bytes.size-1]
    unless points.all (fun i => visible ps i == ranges.any (fun a => a.pos ≤ i && i < a.stop)) do
      throw (IO.userError "effective origin inverse and directory range traversal differ")
    unless !admitted 52 && !admitted 0x3000 && !admitted src.size && admitted 65536 && admitted pos &&
      unseen pos && visible ps (pos-1) && worlds.all (fun q => reached ps q src.size) do
      throw (IO.userError "original file origins differ")
    let some offer := ExtendedLoad.offer? src ps (ps.size-1) pos bytes.size | throw (IO.userError "no extension")
    let image := Coordinates.emit (padded src (pos+bytes.size)) (writes pos)
    let expected := src ++ ByteArray.mk (Array.replicate (pos-src.size) 0) ++ bytes
    unless image == expected && worlds.all (fun q => filePagesWith offer.programs q (fun f => f &&& 4 != 0) pos offer.va bytes.size) do
      throw (IO.userError "allocated bytes or projected permissions differ")
    IO.println s!"{path} {worlds}, {bytes.size} bytes at {pos} / VA {offer.va}, {pos-src.size} padding"
