import Patchelf.CLI.Flags

open Patchelf.CLI

namespace GroupedPrefix

abbrev Value := String × (String ⊕ ByteArray)

theorem projection (a : FlagArgs) (xs ys : List Value) (bytes : ByteArray) :
    ({ a with values := xs ++ ("--allowed-rpath-prefixes", .inr bytes) :: ys } : FlagArgs).groupedSetArgs =
    ({ a with values := xs ++ ys } : FlagArgs).groupedSetArgs := by
  simp [FlagArgs.groupedSetArgs, List.filter_append]

theorem publish (a : FlagArgs) (xs ys : List Value) (bytes : ByteArray) (opts : Options)
    (path : System.FilePath) (src text : ByteArray) (abi : String) :
    let withPrefix := { a with values := xs ++ ("--allowed-rpath-prefixes", .inr bytes) :: ys }
    let plain := { a with values := xs ++ ys }
    mipsOsAbiPath withPrefix withPrefix.groupedSetArgs opts path src text abi =
      mipsOsAbiPath plain plain.groupedSetArgs opts path src text abi := by
  dsimp only
  rw [projection]
  rfl

/-- Every argument set accepted by the earlier grouped gate has the same projection. -/
theorem existing (a : FlagArgs) :
    let old : FlagArgs :=
      {a with values := a.values.filter (·.1 != "--set-os-abi")
              flags := a.flags.filter (!["--print-os-abi","--print-rpath"].contains ·)}
    old.ordinaryPathSet = true → a.groupedSetArgs = old := by
  dsimp only
  intro accepted
  have allowed := (Bool.and_eq_true_iff.mp accepted).2
  simp only [FlagArgs.groupedSetArgs, Bool.and_comm, ← List.filter_filter]
  congr 1
  apply List.filter_eq_self.mpr
  intro kv mem
  have h := List.all_eq_true.mp allowed kv mem
  simp only [List.contains_cons, List.contains_nil, Bool.or_false] at h
  rcases (by simpa using h : kv.1 = "--set-rpath" ∨ kv.1 = "--output" ∨ kv.1 = "--page-size") with h|h|h <;> simp [h]

theorem shrink_excluded (a : FlagArgs) (h : "--shrink-rpath" ∈ a.flags) :
    a.groupedSetArgs.ordinaryPathSet = false := by
  have kept : "--shrink-rpath" ∈ a.groupedSetArgs.flags := by
    simpa [FlagArgs.groupedSetArgs] using h
  simp only [FlagArgs.ordinaryPathSet, Bool.and_eq_false_iff]
  left
  right
  exact List.all_eq_false.mpr ⟨_, kept, by decide⟩

end GroupedPrefix
