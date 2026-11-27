import ElfTheory.Addition

open ElfTheory Editor.Header

/-- Can an original bounded string table host a spelling while its existing
    readers still see their values? Exercise the ordinary setter on that image. -/
def witness? (src name : ByteArray) : Option (Nat × ByteArray) := do
  guard (!name.data.contains 0)
  let l ← VersionOwners.Runtime.route src
  let roles ← VersionOwners.Runtime.observe src
  let before ← Addition.soname src
  let q := PoolUses.queryWith [l.pool] src.size l
  let aux ← (q.run src).toOption
  let principal ← l.refs.mapM fun r => do
    let i ← Word.readAt src r.word.pos r.word.len
    let old ← r.name src
    return (⟨r.pool.pos+i,old.size+1⟩ : Area)
  let frame := (principal ++ l.frame ++ q.spans src).filter (·.overlaps l.pool)
  let raw := name.push 0
  guard (raw.size ≤ l.pool.len)
  let writes := fun i => [(l.pool.pos+i,raw)]
  let i ← (List.range (l.pool.len-raw.size+1)).find? fun i => preserves src frame (writes i)
  let stage := emit src (writes i)
  guard ((q.run stage).toOption == some aux && VersionOwners.Runtime.observe stage == some roles &&
    Addition.soname stage == some before)
  let out ← Addition.setSoname? stage name
  let final ← VersionOwners.Runtime.route out
  let finalAux ← ((PoolUses.queryWith [final.pool] out.size final).run out).toOption
  guard (out.size == src.size && final.pool == l.pool && finalAux.2 == aux.2 && VersionOwners.Runtime.observe out == some roles &&
    Addition.soname out == some (before.map fun xs => xs.dropLast ++ [name]))
  return (i,out)

def main : List String → IO UInt32
  | [file,name] => do
    let src ← IO.FS.readBinFile file
    let some (i,out) := witness? src name.toUTF8 | return 1
    IO.println s!"index={i} bytes={out.size} direct={(Addition.setSoname? src name.toUTF8).isSome}"
    return 0
  | _ => return 2
