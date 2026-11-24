import Editor.ResolutionSearch
import Editor.Dynamic

namespace Editor.ResolutionSearch

private abbrev Name := Nat × ByteArray
private def needed (xs : List Name) := xs.filterMap fun (t,n) => if t == 1 then some n else none
private def runpath (xs : List Name) := xs.findRev? (·.1 == 29)

theorem placement_observations (old : List Name) (p : ByteArray) (absent : runpath old = none) :
    let n := (29,p)
    needed (n :: old) = needed old ∧ needed (old ++ [n]) = needed old ∧
    runpath (n :: old) = some n ∧ runpath (old ++ [n]) = some n := by
  simp only [runpath, List.findRev?_eq_find?_reverse] at absent
  simp [needed, runpath, List.find?_append, absent]

theorem resolve_placement [Monad m] (hint readable : ByteArray → m Bool)
    (old : List Name) (p : ByteArray) (absent : runpath old = none) :
    resolve hint readable ((29,p) :: old) = resolve hint readable (old ++ [(29,p)]) := by
  obtain ⟨a,b,c,d⟩ := placement_observations old p absent
  unfold needed at a b
  unfold runpath at c d
  simp only [resolve, a, b, c, d, Option.orElse_some]

private def duplicate (first last : String) :=
  (resolve (m := Id) (fun _ => false) (fun _ => true)
    [(29,first.toUTF8),(1,"lib".toUTF8),(29,last.toUTF8)]).toOption

#guard duplicate "/new" "/old" == some "lib\x00=/old/lib\x00\x00".toUTF8
#guard duplicate "/old" "/new" == some "lib\x00=/new/lib\x00\x00".toUTF8

end Editor.ResolutionSearch

/-- Reopen the three files through BUILD's production name reader. -/
def main (files : List String) : IO Unit := do
  let [some old, some front, some terminal] ← files.mapM (fun (f : String) => do
    IO.ofExcept (Editor.Dynamic.namedNames? (← IO.FS.readBinFile f))) | throw (IO.userError "expected three dynamic files")
  let n := (29, "/foo:/bar:/xxxxxxxxxxxxxxx".toUTF8)
  unless old == [(1,"libc.so.6".toUTF8)] && front == n :: old && terminal == old ++ [n] do
    throw (IO.userError "unexpected original or emitted names")
