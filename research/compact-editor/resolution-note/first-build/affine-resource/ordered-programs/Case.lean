import Resource
import Editor.ResolutionCache
open Affine Editor Header Dynamic ResolutionNote
open private storage from Editor.ResolutionNote
deriving instance BEq for Entry
def run (input output : String) (page : Option Nat) : IO Unit := do
  let b ← IO.FS.readBinFile input
  let out ← IO.FS.readBinFile output
  let f := format b
  let ((pt,ps),(st,ss)) ← IO.ofExcept (readDirectory b)
  let some ns ← IO.ofExcept (namedNames? b) | throw (IO.userError "no dynamic names")
  let desc ← IO.ofExcept (← ResolutionSearch.descriptor ns)
  let complete := fun (p : Entry) => covered ps p && p.extent == p.file.len && (scan f (p.file.bytes b) 4).2 == p.file.len
  let note := ps.find? fun p => p.kind == 4 && p.alignment ≤ 4 && complete p
  let extra := if note.isNone then some 4 else none
  let body := (note.map (fun p => p.file.bytes b)).getD .empty ++ encode f desc
  let (s,obs) ← IO.ofExcept (storage b ps ss)
  let spans := obs ++ (ss.toList.filter (·.kind != 8)).map (·.file) ++
    (ps.toList.filter (fun p => p.kind != 1 && p.kind != 6)).map (·.file)
  let md := [⟨0,f.headerSize⟩,pt,st]
  let ticket ← IO.ofExcept (fromOriginal b body.size ps ss md s spans 4 page extra)
  let l := ticket.layout
  let v := l.realize b body ps.size extra
  unless (← IO.ofExcept (freshPlace b body ps ss md s spans 4 page extra)) == v do throw (IO.userError "chooser differs")
  let (q,m) ← IO.ofExcept (Section.rows (emit b v.2.2) true)
  let (actual,final) ← IO.ofExcept (Section.rows out true)
  let some carrier := final.find? (·.kind == 4) | throw (IO.userError "missing note carrier")
  let ms ← IO.ofExcept (mappedNotes out final carrier)
  unless q == actual && q.pos == l.off && m.size == final.size &&
    (List.zip m.toList final.toList).all (fun (a,p) => a.base == carrier.base || a == p) &&
    ms.length > 0 && ms.all (· == body) &&
    (← IO.ofExcept (inspect out)) == ⟨some (some desc),[desc]⟩ do
    throw (IO.userError "different final table or descriptor")
  IO.println s!"{ps.size}→{m.size} PHDR={(ps.any (·.kind == 6))} origNote={note.isSome} together={l.together} off={l.off} cut={l.cut} updates={l.updates.map (·.1)} new-load={l.segOff}/{l.segVa} payload={v.1}+{body.size} mapped={ms.length}"
def main : List String → IO Unit
  | [i,o] => run i o none
  | [i,o,"4096"] => run i o (some 4096)
  | _ => throw (IO.userError "expected source and file from first BUILD")
