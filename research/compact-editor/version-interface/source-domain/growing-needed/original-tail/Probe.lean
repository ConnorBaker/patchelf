import GrowthShape
open Editor Header Dynamic FileReading TailGrowth
open private Image Image.strtab Image.load Image.ss Image.ps Image.metadata Image.pointer Image.length Row.operand Image.editReads Image.references Image.pool image assign place from Editor.Dynamic
def checkMove (src : ByteArray) (name : String) (expected : Option ByteArray) : IO Unit := do
  let v ← IO.ofExcept (image src)
  let rs ← IO.ofExcept (Image.references v src)
  let req := replaceNeeded [("librelocanswer.so.1".toUTF8,name.toUTF8)]
  let (support,spans) ← IO.ofExcept (Image.editReads v src rs req)
  let (pool,ix) ← IO.ofExcept (assign (format src) (Image.pool v) rs req false)
  let choice := fromRoom v src pool support spans
  let actual := place v src pool none (some (support,spans)) false
  let l := Image.load v
  IO.println s!"pool {pool.size}, old pos {(Image.strtab v).file.pos}, LOAD end {l.file.stop}, selected {choice.isSome}, ordinary {actual.toOption.map fun ws => ws.map fun (p,b) => (p,b.size)}"
  match expected,choice with
  | some bytes,some ws =>
    unless (rowStorage src (ix++ws.val) v pool "librelocanswer.so.1".toUTF8 (Image.pool v).size).isSome do throw (IO.userError "structural geometry holes")
    let ws' := ix++ws.val
    let dropPtr := ws'.filter (fun (p,_) => p != Row.operand (Image.pointer v))
    let overLen := ws'++[(Row.operand (Image.length v),(format src).encode 1 (format src).width)]
    if [dropPtr,overLen].any (fun writes => (rowStorage src writes v pool "librelocanswer.so.1".toUTF8 (Image.pool v).size).isSome) then
      throw (IO.userError "missing or subsequently overwritten elected operand qualified")
    IO.println s!"all 11 assignments: {(ix++ws.val).map fun (p,b) => (p,b.size)}; five header fields, both bounds and roots qualified"
    unless emit src (ix++ws.val) == bytes do throw (IO.userError "predicted extent growth differs from ordinary replacement")
  | none,none => pure ()
  | _,_ => throw (IO.userError "wrong qualification")
#eval show IO Unit from do
  let root := (← IO.getEnv "GROWTH_CASES").get!
  for tag in ["default-fresh","single-fresh"] do
    let d := root++"/"++tag
    let src ← IO.FS.readBinFile (d++"/mid.so")
    let name ← IO.FS.readFile (d++"/new")
    checkMove src name (some (← IO.FS.readBinFile (d++"/seq.so")))
    let v ← IO.ofExcept (image src)
    let hole := (Image.load v).file.stop
    checkMove (src.set! hole 1) name none
