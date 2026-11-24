import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic
open private Image Image.load Image.ps Image.ss Image.strtab Image.metadata Image.pool Image.atPool retainIndices place tailPool? poolFields from Editor.Dynamic

private def views (ws : Writes) := ws.map fun (pos,b) => (pos,b.size)

private def observe (src target file : ByteArray) : Except String String := do
  let request := setSearchPath false target
  let a ← nameAssignment src request false
  let v := a.v
  let (memory,spans) := a.support
  let indices ← retainIndices src a.pool spans a.rs request false a.tags
  let winner ← place v src a.pool none (some a.support) false
  let staged := emit src (indices ++ (Image.atPool v) a.clean ++ winner)
  let published ← edit src request
  unless published == file do throw "ordinary SET returned different bytes"
  let tail := fun l stay => (tailPool? v src a.pool memory.ranges spans l stay).filter (preserves src spans)
  let tailResults := (tail (Image.load v) true).isSome :: (tail (Image.load v) false).isSome ::
    [(Image.ps v).any fun p => p.base != (Image.load v).base && (tail p false).isSome]
  let policies ← [true,false].mapM fun residue => do
    let l ← freshLayout src a.pool.size (Image.ps v) (Image.ss v) (Image.metadata v) memory spans (Image.strtab v).alignment none
      (keepSectionResidue := residue)
    let fields ← poolFields v src l.pos l.va a.pool.size
    let writes := l.writes src.size a.pool ++ fields
    let first := emit src (indices ++ (Image.atPool v) a.clean ++ writes)
    return s!"{residue} pool@{l.pos}/{l.va} fixed={views l.fixed} leading={l.lead.size} fields={fields.length} kept={preserves src spans writes} winner={winner == writes} public={file == first}"
  return s!"pool {(Image.pool v).size}->{a.pool.size} spans={spans.length} tails={tailResults} placement={views winner} stagePublic={file == staged}\n{String.intercalate "\n" policies}"

def main (args : List String) : IO Unit := do
  let [input,target,final] := args | throw (IO.userError "usage: stripped.lean SOURCE TARGET-BYTES PUBLISHED")
  let result ← IO.ofExcept (observe (← IO.FS.readBinFile input) (← IO.FS.readBinFile target)
    (← IO.FS.readBinFile final))
  IO.println result
