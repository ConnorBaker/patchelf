import Window
import Editor.FirstRunpath
open Editor Header CallbackSource

/-- Every source window used in the search is exactly the window of the materialized file. -/
theorem plannedFile (r : Resource) (src : ByteArray) :
    let original := View.source src
    let zeros : View := ⟨r.next-src.size,fun i j => ⟨Array.replicate (min j (r.next-src.size)-i) 0⟩⟩
    let base := (original.join zeros).join (original.cut r.page r.stop)
    r.writes.foldl View.write base = View.source (emit (r.base src) r.writes) := by
  have zero (n : Nat) :
      (⟨n, fun i j => ⟨Array.replicate (min j n-i) 0⟩⟩ : View) = View.source ⟨Array.replicate n 0⟩ := by
    ext : 1
    · change n = (Array.replicate n (0 : UInt8)).size
      simp
    · funext i j
      change (ByteArray.mk _) = ByteArray.mk _
      simp
      omega
  simp only [zero, View.cut_source, View.join_source]
  exact View.schedule_eq _ _
