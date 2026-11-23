import ShiftedWord
import Lean
open Lean Elab Term Meta
elab "hidden% " term:ident " from " mod:ident : term => do
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod.getId term.getId)
open Editor Header Dynamic
private abbrev captured (e : Except String α) : Except String {x // e = .ok x} := MonadAttach.attach (m := ExceptT String Id) e

def check (src name : ByteArray) : Except String (ByteArray × Nat × Nat) := do
  let q ← eofPool src name
  let ⟨ops,ho⟩ ← captured ((hidden% Editor.Dynamic.Image.operands from Editor.Dynamic) q.v src)
  let ⟨rs,hr⟩ ← captured ((hidden% Editor.Dynamic.records from Editor.Dynamic) ((hidden% Editor.Dynamic.Image.pool from Editor.Dynamic) q.v) ops)
  let ws := (src.size,q.choice.bytes)::q.later
  let placed := emit src ws
  let d := ((hidden% Editor.Dynamic.Image.dynamic from Editor.Dynamic) q.v).file
  let f := Header.format src
  let old ← wordsIn f (d.bytes src)
  let edge := d.pos+old.length*(2*f.width)
  let lead := f.encode 29 f.width ++ f.encode q.choice.index f.width
  let raw := lead++placed.extract d.pos edge
  let later := [(d.pos,raw)]
  if range : edge ≤ src.size then
    for op in ops do
      let a : Area := ⟨(hidden% Editor.Dynamic.Operand.offset from Editor.Dynamic) op,(hidden% Editor.Dynamic.Operand.width from Editor.Dynamic) op⟩
      let moving := match (hidden% Editor.Dynamic.Operand.role from Editor.Dynamic) op with
        | .dynamic _ | .earlierSoname => true
        | _ => false
      let dst : Area := ⟨if moving then a.pos+lead.size else a.pos,a.len⟩
      let value := (hidden% Editor.Dynamic.Operand.index from Editor.Dynamic) op
      if ok : a.stop ≤ src.size ∧ ws.all (fun w => decide (a.stop ≤ w.1 ∨ w.1+w.2.size ≤ a.pos)) ∧
          (if moving then d.pos ≤ a.pos ∧ a.stop ≤ edge else a.stop ≤ d.pos ∨ d.pos+lead.size+(edge-d.pos) ≤ a.pos) then
        let ⟨actual,had⟩ ← captured (f.read (a.bytes src) 0 a.len)
        if eq : actual = value then
          have transport := retained_word q a lead d.pos edge moving ok.1 range
            (fun w hw => of_decide_eq_true (List.all_eq_true.mp ok.2.1 w hw)) ok.2.2
          have _ : f.read (dst.bytes (emit src (ws++later))) 0 a.len = .ok value := by
            rw [emit,List.foldl_append]; change f.read (dst.bytes (raw.copySlice 0 placed d.pos raw.size)) 0 a.len = _
            rw [show dst.bytes _ = _ from transport]; exact eq ▸ had
        else throw "old operand differs"
      else throw "unenrolled moved operand"
    if h : d.pos+raw.size ≤ src.size then
      have law := q.names ho hr later (by intro w hw; simp [later] at hw; subst w; exact h)
      return (emit src (ws++later),rs.length,q.choice.index)
  throw "prefix outside original file"

def main (args : List String) : IO Unit := do
  let [mid,watched] := args | throw (IO.userError "mid watched")
  let pristine ← IO.FS.readBinFile mid
  for (label,src,n) in [("official",pristine,26),("interior",pristine.set! 1352 18,26),
      ("inside",pristine,3705),("last",pristine,3706),("next",pristine,3707),("relative",← IO.FS.readBinFile watched,26)] do
    let name := if n==26 then "/foo:/bar:/xxxxxxxxxxxxxxx".toUTF8 else ⟨(Array.replicate (n-1) 120).insertIdx! 0 47⟩
    let res := check src name
    let full := prependNames src 29 [name] (some 4096)
    match res,full with
    | .ok (bytes,refs,index), .ok actual =>
      unless actual == bytes do throw (IO.userError "wrong selected bytes")
      let roles ← IO.ofExcept (observe src)
      let fresh ← IO.ofExcept (observe actual)
      let ns ← IO.ofExcept (Dynamic.read actual)
      unless fresh == (.dynamic 29,name)::roles && ns.head? == some (29,name) do throw (IO.userError "wrong fresh output")
      if label == "official" then
        let f := Header.format src
        let forged := emit actual [(1364,f.encode 1 4),(1368,f.encode 16 4)]
        let freshNames ← IO.ofExcept (Dynamic.read forged)
        unless freshNames == ns++[(1,"libc.so.6".toUTF8)] && ((← IO.ofExcept (f.read actual 1352 4)) == 74) &&
            ((← IO.ofExcept (f.read actual 1360 4)) == 16) do throw (IO.userError "shifted word control")
        IO.println "shifted source NEEDED index16 reads 74 at old 1352 and 16 at 1360; additional supplied declaration extends the roster"
      let pm ← IO.ofExcept (Section.rows actual true)
      IO.println s!"{label} qualified original={src.size}, chosen={index}, refs={refs}, bytes={bytes.size}, phnum={pm.2.size}, needed={ns[1]?.map (String.fromUTF8? ·.2)}"
    | .error e,.ok bytes =>
      unless label == "next" do throw (IO.userError e)
      IO.println s!"{label} outside EOF family: {e}, ordinary={bytes.size}, phnum={(← IO.ofExcept (Section.rows bytes true)).2.size}"
    | .error e,.error why =>
      unless label == "relative" do throw (IO.userError e)
      IO.println s!"{label} refused: {e}, ordinary={why}"
    | _,_ => throw (IO.userError "mismatched verdict")
