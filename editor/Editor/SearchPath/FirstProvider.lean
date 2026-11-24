import Editor.SearchPath.Selection
import Init.Data.List.SplitOn.Lemmas
namespace FirstProvider

private def bytes (b : ByteArray) := b.data.toList
private def arr (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩
/-- Empty RUNPATH supplies no directory; otherwise every colon delimits a search position. -/
def directories (b : ByteArray) : List ByteArray :=
  if b.isEmpty then [] else ((bytes b).splitOn 58).map arr

private theorem concat (xs : List ByteArray) (pre : ByteArray) :
    bytes (xs.foldl (·++·) pre) = bytes pre ++ (xs.map bytes).flatten := by
  induction xs generalizing pre with
  | nil => simp
  | cons d ds ih => rw [List.foldl_cons,ih]; simp [bytes,ByteArray.data_append]

private theorem inter (ds : List ByteArray) :
    bytes ((ds.intersperse ":".toUTF8).foldl (·++·) .empty) = [58].intercalate (ds.map bytes) := by
  rw [concat]
  change [] ++ _ = _
  rw [List.nil_append]
  unfold List.intercalate
  congr 1
  induction ds with
  | nil => rfl
  | cons a rest ih => cases rest <;> simp_all; decide

private theorem regular (ds : Array ByteArray) (nonempty : ds.toList ≠ [])
    (clean : ∀ d ∈ ds.toList, (58 : UInt8) ∉ bytes d) :
    let b := (ds.toList.intersperse ":".toUTF8).foldl (·++·) ByteArray.empty
    ((bytes b).splitOn 58).map arr = ds.toList := by
  dsimp only
  rw [inter,List.splitOn_intercalate _ (by simpa using clean) (by simpa using nonempty)]
  simp [List.map_map,Function.comp_def,arr,bytes]

theorem rendered (ds : Array ByteArray) (hit : ByteArray → Bool)
    (clean : ∀ d ∈ ds.toList, (58 : UInt8) ∉ bytes d) :
    (directories (render ds)).find? hit = ds.toList.find? hit := by
  rcases ds with ⟨ds⟩
  cases ds with
  | nil => rfl
  | cons d rest =>
    have decoded := regular ⟨d::rest⟩ (by simp) clean
    dsimp only at decoded
    unfold render directories
    split
    · rename_i singleton
      have len : rest.length = 0 := by simpa using (Bool.and_eq_true_iff.mp singleton).1
      have last : d = .empty := by
        have e := (Bool.and_eq_true_iff.mp singleton).2
        change (d.data == ByteArray.empty.data) = true at e
        exact ByteArray.ext (beq_iff_eq.mp e)
      subst d; obtain rfl := List.length_eq_zero_iff.mp len
      change (([ByteArray.empty,ByteArray.empty] : List ByteArray).find? hit) = [ByteArray.empty].find? hit
      cases h : hit ByteArray.empty <;> simp [h]
    · rename_i other
      split
      · rename_i empty
        have emptyBytes (b : ByteArray) (hh : b.isEmpty = true) : bytes b = [] := by
          rcases b with ⟨⟨xs⟩⟩; cases xs <;> first | rfl | contradiction
        have bzero : (bytes ((⟨d::rest⟩ : Array ByteArray).toList.intersperse ":".toUTF8 |>.foldl (·++·) .empty)) = [] := by
          exact emptyBytes _ empty
        rw [bzero] at decoded
        change [ByteArray.empty] = d::rest at decoded
        cases decoded; exact (other (by decide)).elim
      · rw [decoded]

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
