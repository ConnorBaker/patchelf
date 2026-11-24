import OriginalImage
open Editor Header Dynamic
open private Image Image.pool Image.load Image.references Image.editReads Image.names image assign from Editor.Dynamic

private def sourceShape (src : ByteArray) (ws : Writes) (pool old : ByteArray) : Option Bool := do
  let ⟨v,hv⟩ ← Wheel.acquire (image src)
  let ⟨dirs,hd⟩ ← Wheel.acquire (readDirectory src)
  let ⟨known⟩ ← TableTransport.directories src ws pool.size
  have published : readDirectory (emit src ws) = .ok (TableTransport.proposal v pool.size dirs) := by
    obtain ⟨_,_,_,_,_⟩ := known
    simp_all
  return (TableTransport.structural src ws dirs v pool old published).isSome

#eval show IO Unit from do
  let root := (← IO.getEnv "GROWTH_CASES").get!
  for tag in ["default-fresh","single-fresh"] do
    let d := root++"/"++tag
    let src ← IO.FS.readBinFile (d++"/mid.so")
    let alias ← IO.FS.readBinFile (d++"/pht.so")
    let old := "librelocanswer.so.1".toUTF8; let new := (← IO.FS.readFile (d++"/new")).toUTF8
    let req := replaceNeeded [(old,new)]
    let some ⟨(ws,g),_⟩ := TableTransport.originalImage src old new | throw (IO.userError "baseline")
    let pool := Image.pool g; let original ← IO.ofExcept (image src)
    let start := (Image.load original).file.stop
    for i in [0,pool.size-1] do
      let bad := pool.set! i 65
      let puts := ws.map (fun (p,b) => if p == start && b == pool then (p,bad) else (p,b))
      unless (sourceShape src puts bad old == some false) &&
        (Wheel.predicted src puts).isNone && (image (emit src puts)).toOption.isNone do throw (IO.userError "unterminated pool accepted")
    let v ← IO.ofExcept (image alias)
    let rs ← IO.ofExcept (Image.references v alias)
    let (m,spans) ← IO.ofExcept (Image.editReads v alias rs req)
    let actual ← IO.ofExcept (edit alias req none)
    let observed ← IO.ofExcept (read actual)
    let namesOK := observed.contains (1,new)
    let general := (Wheel.predicted alias ws).isSome
    let specialized := sourceShape alias ws pool old
    unless namesOK && general && specialized == some false &&
      (TailGrowth.fromRoom v alias pool m spans).isNone && actual != emit alias ws do throw (IO.userError "PHT subscriber classification")
    IO.println s!"{tag}: corrupt first/last pool byte rejected by both proofs and reader; PROGBITS exposes PHT, original-tail candidate geometry general={general} source={specialized}. Ordinary replacement used different {actual.size}-byte file, requested NEEDED present."
