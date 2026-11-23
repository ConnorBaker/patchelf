import Projection
namespace WindowFile
open Editor Header Interpreter
private abbrev captured (a : Except String α) : Except String {x // a = .ok x} :=
  match a with | .ok x => .ok ⟨x,rfl⟩ | .error e => .error e

structure Field (b path : ByteArray) where
  s : Section.Site
  t : Section.Table
  p : Entry
  selected : Interpreter.site b = .ok s
  programs : Interpreter.rows b true = .ok t
  first : firstInterp t = .ok p
  mapping : coherent s t p = true
  bytes : s.entry.file.bytes b = path.push 0

/-- Re-elect both directories in the original scheduled windows. All field values
    come from an untouched interval in the input to the pool allocator. -/
def atPlacement (src path : ByteArray) (ws : Writes) :
    Except String (Field (emit src ws) path) := do
  let f := ws.foldl put (original src)
  let table := Section.rowsUsing f.len f.read
  let ⟨s,hs⟩ ← captured (Section.siteUsing ".interp".toUTF8 (f.read 0 64) (table false)
    (fun a => f.read a.pos a.stop))
  let ⟨t,ht⟩ ← captured (table true)
  let ⟨p,hp⟩ ← captured (firstInterp t)
  let field := s.entry.file
  if ok : coherent s t p && field.stop ≤ src.size && decide (field.bytes src = path.push 0) &&
      ws.all (fun w => field.stop ≤ w.1 || w.1+w.2.size ≤ field.pos) then
    return (by
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true] at ok
      have owned := (original_field ok.1.1.2 ok.2).trans ok.1.2
      have e : f = original (emit src ws) := fold_original src ws
      exact ⟨s,t,p,by dsimp only [table] at hs; rwa [e] at hs,by dsimp only [table] at ht; rwa [e] at ht,
        hp,ok.1.1.1,owned⟩)
  throw "placement lacks common original interpreter field"
end WindowFile
