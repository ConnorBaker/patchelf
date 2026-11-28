import Editor.SearchPath.Selection
import Init.Data.List.SplitOn.Lemmas
namespace FirstProvider
open Editor.SearchPath

private abbrev bytes (b : ByteArray) := b.data.toList
private def arr (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩
/-- Empty RUNPATH supplies no directory; otherwise every colon delimits a search position. -/
def directories (b : ByteArray) : List ByteArray :=
  if b.isEmpty then [] else ((bytes b).splitOn 58).map arr

private theorem spelling (ds : List ByteArray) :
    bytes ((ds.intersperse ":".toUTF8).foldl (· ++ ·) .empty) = [58].intercalate (ds.map bytes) := by
  rw [←List.foldl_map_hom (g := bytes) (f' := List.append) (by simp [bytes, ByteArray.data_append])]
  change _ = ((ds.map bytes).intersperse [58]).flatten
  change ((ds.intersperse ":".toUTF8).map bytes).foldl (fun x y => x ++ id y) [] = _
  rw [List.foldl_append_eq_append]; simp only [List.map_id_fun,List.nil_append]
  congr 1
  induction ds with
  | nil => rfl
  | cons d ds ih => cases ds <;> simp_all; decide

theorem rendered (ds : Array ByteArray) (hit : ByteArray → Bool)
    (clean : ∀ d ∈ ds.toList, (58 : UInt8) ∉ bytes d) :
    (directories (render ds)).find? hit = ds.toList.find? hit := by
  rcases ds with ⟨ds⟩
  cases ds with
  | nil => rfl
  | cons d rest =>
    let b := ((d::rest).intersperse ":".toUTF8).foldl (· ++ ·) ByteArray.empty
    have inv : ((bytes b).splitOn 58).map arr = d :: rest := by
      rw [show bytes b = _ from spelling (d::rest),
        List.splitOn_intercalate _ (by simpa using clean) (by simp)]
      simp [List.map_map,Function.comp_def,arr,bytes]
    by_cases h : b.isEmpty
    · have hb : b = ByteArray.empty := by simpa [ByteArray.isEmpty] using h
      have empty : bytes b = [] := hb ▸ rfl
      rw [empty] at inv
      change [ByteArray.empty] = d :: rest at inv
      cases inv
      change ([ByteArray.empty,ByteArray.empty].find? hit) = [ByteArray.empty].find? hit
      cases h : hit ByteArray.empty <;> simp [h]
    · change (directories (if b.isEmpty && _ then _ else b)).find? hit = _
      simpa [h,directories] using congrArg (List.find? hit) inv

private theorem split_clean (xs acc : List UInt8) (free : (58 : UInt8) ∉ acc) :
    ∀ d ∈ List.splitOnPPrepend (· == 58) xs acc, (58 : UInt8) ∉ d := by
  induction xs generalizing acc with
  | nil => simp [List.splitOnPPrepend,free]
  | cons a xs ih =>
    by_cases sep : a = 58
    · simpa [List.splitOnPPrepend,sep,free] using (ih [] (by simp))
    · simpa [List.splitOnPPrepend,sep] using (ih (a::acc) (by simp [Ne.symm sep,free]))

private theorem dirs_clean (b : ByteArray) : ∀ d ∈ directories b, (58 : UInt8) ∉ bytes d := by
  unfold directories
  split
  · simp
  · intro d hd; obtain ⟨xs,h,rfl⟩ := List.mem_map.mp hd
    exact split_clean _ [] (by simp) _ h

/-- Under unrestricted search, the first eligible directory for every requested name is the same
    on the original spelling and on the bytes actually returned by shrink. -/
theorem first_shrink (path : ByteArray) (needed : List ByteArray) (probe : ByteArray → Bool)
    (name : ByteArray) (required : name ∈ needed) (hit : ByteArray → Bool)
    (stable : ∀ d ∈ directories path, d[0]? = some 47 → hit d = probe (d.push 47 ++ name)) :
    (directories (Editor.SearchPath.shrink (m := Id) probe path needed [])).find? hit =
      (directories path).find? hit := by
  rw [calculation,show Editor.SearchPath.components path true = directories path from rfl,rendered _ hit]
  · exact first_selected probe hit name _ stable needed required
  · exact closed _ probe _ _ (dirs_clean path) (by simp)

end FirstProvider
