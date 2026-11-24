import Editor.SymbolRename
import Editor.SymbolVersion
import Batteries.Tactic.OpenPrivate

private theorem okBind (a : α) (k : α → Except ε β) : (Except.ok a >>= k) = k a := rfl
private theorem okMap (a : α) (f : α → β) : f <$> (.ok a : Except ε α) = .ok (f a) := rfl
namespace Editor.SymbolRename
def originalRead (src : ByteArray) : Except String Reading := do
  let (sym,strings,version,hashes) ← Dynamic.symbolOwners src
  let f := Header.format src
  let width := f.pick 16 24
  let rs ← Dynamic.symbolRows src sym strings version fun _ p n => pure (n,src.extract (p+4) (p+width))
  let (names,descriptors) := rs.unzip
  let indices ← hashes.mapM fun h => SymbolHash.observe f (h.kind != 5) (h.file.bytes src) names
  return ⟨names,descriptors,version.map (fun v => v.file.bytes src),indices,← Dynamic.observe src⟩

theorem sameReader (src : ByteArray) : read src = originalRead src := by
  cases h : Dynamic.symbols src with
  | error e => simp [read,originalRead,Dynamic.symbolOwners,h,bind,Except.bind]; rfl
  | ok s =>
    simp only [read,originalRead,Dynamic.symbolOwners,h,okMap,okBind,Dynamic.Symbols.names_eq]

end Editor.SymbolRename
