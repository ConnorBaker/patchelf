import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic
open private Image Image.pool image Image.has Image.references prependBody place require from Editor.Dynamic
open private atIndex stored from Editor.StringPool
namespace StoredPath

/-- The index picked by the real original-pool scan, including incumbent priority. -/
def elected (pool path : ByteArray) (index : Nat) : Prop :=
  ∃ h : StringPool.lookup pool index = .ok path, (atIndex pool path 0 <|> stored pool path) = some ⟨index,h⟩

theorem resident (h : elected pool path index) (clean : 0 ∉ path.data) :
    (StringPool.internAt pool 0 path clean).bytes = pool ∧ (StringPool.internAt pool 0 path clean).index = index := by
  obtain ⟨found,h⟩ := h; simp [StringPool.internAt,h]

/-- For one originally resident string, the constructor never consults the page-size argument. -/
theorem residentPage (src path : ByteArray) (v : Image) (source : image src = .ok v)
    (clean : 0 ∉ path.data) (stored : elected (Image.pool v) path index)
    (absent : Image.has v 15 = false ∧ Image.has v 29 = false) (cache : cacheMarker src = false)
    (pg : Option Nat) : insertPath src 29 path pg = insertPath src 29 path none := by
  obtain ⟨same,idx⟩ := resident stored clean
  have b (t : Bool) : prependBody v src 29 [path] pg t = prependBody v src 29 [path] none t := by
    cases t <;> simp [prependBody,absent.1,absent.2,cache,clean,same,idx,place,emit,
      require,List.forIn_cons,List.forIn_nil,bind,Except.bind,pure,Except.pure]
  have c (t : Bool) : prependChecked src 29 [path] pg t = prependChecked src 29 [path] none t := by
    simp only [prependChecked,witness_ok source,bind,Except.bind,b]
  simp only [insertPath,insertPathChecked,c]
end StoredPath
