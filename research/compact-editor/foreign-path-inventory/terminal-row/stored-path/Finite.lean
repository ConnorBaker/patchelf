import Page
import Terminal
import Fixture
open Editor Header Dynamic StoredPath
open private Image Image.pool image Image.has from Editor.Dynamic
open private atIndex stored from Editor.StringPool
namespace StoredFixture

def suffixes (b : ByteArray) : List ByteArray := Id.run do
  let some v := (image b).toOption | return []
  return ((List.range (Image.pool v).size).filterMap fun i => (StringPool.lookup (Image.pool v) i).toOption).filter (!·.isEmpty) |>.eraseDups

/-- The expected physical location is the original table's first terminator. -/
def expected (src path : ByteArray) : Option ByteArray := do
  let v ← (image src).toOption
  let hit ← atIndex (Image.pool v) path 0 <|> stored (Image.pool v) path
  let (s,_) ← (prefixSite src).toOption
  let rows ← (wordsIn (format src) (s.entry.file.bytes src)).toOption
  return TerminalRow.write src (s.entry.file.pos + (rows.length-1)*(2*(format src).width)) hit.val

def Result (src path : ByteArray) : Prop := ∃ b, expected src path = some b ∧
  (∀ pg, insertPath src 29 path pg = .ok b) ∧ Prepended src b 29 [path] true

private def checkOne (src path : ByteArray) : Option (PLift (Result src path)) := do
  let ⟨v,hsrc⟩ ← (witness (image src)).toOption
  let ⟨hit,hhit⟩ ← (atIndex (Image.pool v) path 0 <|> stored (Image.pool v) path).attach
  let ⟨out,hexp⟩ ← (expected src path).attach
  if h : 0 ∉ path.data ∧ Image.has v 15 = false ∧ Image.has v 29 = false ∧ cacheMarker src = false then
    match hhead : prependChecked src 29 [path] none false with
    | .ok _ => none
    | .error _ => do
      let ⟨last,hlast⟩ ← (witness (prependChecked src 29 [path] none true)).toOption
      if eq : last.val = out then
        have fixed : insertPath src 29 path none = .ok last.val := by
          simp only [insertPath,insertPathChecked,hhead,hlast,Except.map]; rfl
        have same := residentPage src path v hsrc h.1 ⟨hit.property,hhit⟩ ⟨h.2.1,h.2.2.1⟩ h.2.2.2
        return ⟨out,hexp,fun pg => (same pg).trans (eq ▸ fixed),eq ▸ last.property⟩
      else none
  else none

private theorem finiteCertificate : (suffixes original).all (fun path => (checkOne original path).isSome) := by native_decide

theorem allStored (path : ByteArray) (hp : path ∈ suffixes original) : Result original path :=
  ((checkOne original path).get (List.all_eq_true.mp finiteCertificate path hp)).down

#print axioms allStored
end StoredFixture
