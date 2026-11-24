import Slot

namespace Fit.Origin

/-- Search the package's single literal $ORIGIN/subdir for one bare direct dependency. -/
def relative (roles : List (Nat × ByteArray)) : Except String ByteArray := do
  let [(1, name), (29, path)] := roles | throw "requires one NEEDED then RUNPATH"
  let [dir] := Editor.SearchPath.components path true | throw "requires one search directory"
  let token := "$ORIGIN/".toUTF8
  let sub := dir.extract token.size dir.size
  unless dir.extract 0 token.size == token && !sub.isEmpty && !sub.data.contains 36 &&
    !sub.data.contains 47 && !name.isEmpty && !name.data.contains 36 && !name.data.contains 47 do
    throw "requires a literal origin subdirectory and a bare name"
  return sub.push 47 ++ name

def select (origin : ByteArray) (available : ByteArray → Bool) (roles : List (Nat × ByteArray)) :=
  (relative roles).map fun rel => [origin.push 47 ++ rel].find? available

/-- The same emitted bytes can be interpreted in every admitted directory environment. -/
theorem environments {src out : ByteArray} {text : String} (built : Fit.Published src out text)
    (source : Editor.Dynamic.pathNames? src = .ok (some [(1,name),(29,old)]))
    (path : relative [(1,name),(29,text.toUTF8)] = .ok rel) (origin : ByteArray) (available : ByteArray → Bool) :
    let file := origin.push 47 ++ rel
    let observed := Except.ok (ε := String) (if available file then some file else none)
    (Editor.Dynamic.read out).bind (select origin available) = observed ∧
      ((Editor.Dynamic.pathNames? out).bind fun rs => rs.elim (.error "missing path") (select origin available)) = observed := by
  obtain ⟨_,_,original,rows,query⟩ := built.2.2.1
  rw [source] at original
  simp at original
  obtain ⟨rfl,rfl⟩ := original
  rw [rows,query]
  change select origin available _ = _ ∧ select origin available _ = _
  unfold select
  rw [path]
  cases flag : available (origin.push 47 ++ rel) <;> simp [Except.map,flag]

theorem void : relative [(1,"libfit.so".toUTF8),(29,"$ORIGIN/void".toUTF8)] = .ok "void/libfit.so".toUTF8 := by
  decide +kernel

end Fit.Origin
