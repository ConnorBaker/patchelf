import Editor.StringPool
import Batteries.Tactic.OpenPrivate

open private stored atIndex from Editor.StringPool
namespace Editor.StringPool
theorem originalSuffix {pool name : ByteArray} (i : Nat) (clean : 0 ∉ name.data)
    (spells : lookup pool i = .ok name) :
    let chosen := internAt pool i name clean false (some pool.size)
    chosen.index = i ∧ chosen.bytes = pool := by
  have hit : atIndex pool name i = some ⟨i,spells⟩ := by
    unfold atIndex
    split <;> rename_i h <;> rw [spells] at h
    · cases h; simp
    · contradiction
  simp [internAt,stored,hit]

theorem versionAppend (pool name : ByteArray) (clean : 0 ∉ name.data) :
    let chosen := internAt pool pool.size name clean false (some pool.size)
    chosen.index = pool.size ∧ chosen.bytes = pool ++ name.push 0 := by
  have endOfPool : lookup pool pool.size = .error "invalid string-table reference" := by
    have e : pool.data.extract pool.size pool.size = #[] := Array.extract_size_left
    simp [lookup,e,Array.findIdx?,Array.findIdx?.loop]
  have miss : atIndex pool name pool.size = none := by
    unfold atIndex
    split <;> rename_i h <;> rw [endOfPool] at h
    contradiction
  simp [internAt,stored,miss]
end Editor.StringPool
