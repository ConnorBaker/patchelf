import Mathlib.Logic.Equiv.Basic
import ElfInput

namespace VersionTransport

/-- Exactly the ordered filter on requester-local keys used before the unique version demand. -/
theorem sameDemand (e : Nat → Nat) (one : ∀ {a b}, e a = e b → a = b) (k : Nat) (rows : List (Nat × α)) :
    (((rows.map (Prod.map e id)).filter (·.1 == e k)).map Prod.snd) = (rows.filter (·.1 == k)).map Prod.snd := by
  have eq (a b : Nat) : (e a == e b) = (a == b) := Bool.eq_iff_iff.mpr (by simpa using (Iff.intro one (congrArg e) : e a = e b ↔ a = b))
  rw [List.filter_map]
  simp [List.map_map,Function.comp_def,eq]

def exchange := Equiv.swap 15 29

theorem sameSlot (e : Nat → Nat) (he : Function.Injective e) (k : Nat) (events : List (Nat × (Slot → Slot))) :
    atSlot (e k) (events.map (Prod.map e id)) = atSlot k events := by
  unfold atSlot
  rw [sameDemand e (fun h => he h)]

/-- glibc allocates through the highest positive key, even if a row at the demanded key is absent. -/
theorem reaches_max (keys : List Nat) (k : Nat) :
    reaches keys k ↔ 0 < keys.foldl max 0 ∧ k ≤ keys.foldl max 0 := by
  simp only [List.foldl_max,Nat.zero_max]
  cases maximum : keys.max? with
  | none => simp [List.max?_eq_none_iff.mp maximum,reaches]
  | some high =>
    obtain ⟨present, upper⟩ := List.max?_eq_some_iff.mp maximum
    simp only [reaches,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,Option.getD_some]
    exact ⟨fun ⟨j,mem,pos,le⟩ => ⟨Nat.lt_of_lt_of_le pos (upper j mem),Nat.le_trans le (upper j mem)⟩,
      fun h => ⟨high,present,h⟩⟩

/-- Given an original allocated key, exactly one additional allocation condition is needed.
The two saved arrays may have different lengths. -/
theorem transport_iff (e : Nat → Nat) (inj : Function.Injective e) (k : Nat)
    (rows : List (Nat × (Slot → Slot))) (source : reaches (rows.map Prod.fst) k) :
    lookupSlot (rows.map (Prod.map e id)) (e k) = lookupSlot rows k ↔
      reaches ((rows.map (Prod.map e id)).map Prod.fst) (e k) := by
  simp [lookupSlot,source,sameSlot e inj]

#guard (lookupSlot [requirement 29 42 "o".toUTF8 "v".toUTF8] 15).any (·.hash == 0)
#guard (lookupSlot [requirement 15 42 "o".toUTF8 "v".toUTF8] 29).isNone
#guard !(reaches [] 0) && !(reaches [0] 0) && reaches [1] 0
#guard let rows := [requirement 29 7 "x".toUTF8 "V".toUTF8, requirement 4 5 "y".toUTF8 "W".toUTF8]
       let changed := rows.map (Prod.map exchange id)
       [3,4].all fun k => (lookupSlot rows k).isSome && lookupSlot rows k == lookupSlot changed k

-- The mixed-version package uses DEP and PUB at 15 and 29. Putting the definition at 15
-- instead exercises its overwrite: glibc clears the filename and leaves the requirement's hidden bit.
private def occupied (index : Nat) :=
  [requirement 0x800f (Editor.SymbolHash.sysvHash "DEP".toUTF8) "libdep.so".toUTF8 "DEP".toUTF8,
   definition index 0 (Editor.SymbolHash.sysvHash "PUB".toUTF8) "PUB".toUTF8]

#guard (atSlot 15 (occupied 29)).owner == some "libdep.so".toUTF8
#guard atSlot 29 ((occupied 29).map (Prod.map exchange id)) == atSlot 15 (occupied 29)
#guard atSlot 15 (occupied 15) == ⟨Editor.SymbolHash.sysvHash "PUB".toUTF8, some "PUB".toUTF8, none, true⟩
#guard atSlot 15 ((occupied 15).map (Prod.map id id)) == atSlot 15 (occupied 15)
#guard atSlot 1 [definition 1 1 42 "wrapper.so".toUTF8] == {}

/-- Preserve the high bit separately from the low-fifteen-bit join key. -/
def word (w : Nat) := w / 32768 * 32768 + exchange (w % 32768)

theorem fields (w : Nat) :
    word w % 32768 = exchange (w % 32768) ∧ word w / 32768 = w / 32768 := by
  have bound : exchange (w % 32768) < 32768 := by
    simp [exchange,Equiv.swap_apply_def]
    split <;> try decide
    split <;> first | decide | exact Nat.mod_lt _ (by decide)
  unfold word
  constructor <;> omega

theorem oldKey (slot : Nat) (clear : slot < 32768) : slot &&& 0x7fff = slot :=
  Nat.and_two_pow_sub_one_of_lt_two_pow (n := 15) clear

theorem fixed (i : Nat) (h : i ≠ 15 ∧ i ≠ 29) : exchange i = i :=
  Equiv.swap_apply_of_ne_of_ne h.1 h.2

#guard word 0x800f == 0x801d && word 1 == 1 && word 2 == 2 && word 0xff00 == 0xff00
end VersionTransport

/-- The real requester reader joins both original JUMP_SLOT addresses and their elected ordinals. -/
def main (args : List String) : IO Unit := do
  let incomplete::full::rebound::flagged::different::occupied := args | throw <| IO.userError "expected partial, complete, rebound and high-bit control"
  let read := fun f => do
    return PackageBinding.ElfInput.readSlots (← IO.FS.readBinFile f) [0x20000,0x20008]
  unless (← read incomplete) matches .error "unresolved version slot" do
    throw <| IO.userError "partial edit left the second import mismatched"
  let a ← IO.ofExcept (← read full)
  let b ← IO.ofExcept (← read rebound)
  let h ← IO.ofExcept (← read flagged)
  let d ← IO.ofExcept (← read different)
  let demand (name version : String) : PackageBinding.Import :=
    { owner := "libhiapi.so".toUTF8, symbol := name.toUTF8, version := version.toUTF8 }
  let want := ["anchor", "api"].map (demand · "VERS_1")
  unless a == b && a.imports == want do throw <| IO.userError "edited requester readings differ"
  unless h == a && d.imports == [demand "anchor" "VERS_2",demand "api" "VERS_1"] do
    throw <| IO.userError "version join did not separate the low index from its raw high bit"

  if !occupied.isEmpty then
    let [src,retag,merge,requirements,runtime,complete] := occupied.take 6 |
      throw <| IO.userError "expected six occupied-key comparisons"
    let versions := fun f => do return (← IO.ofExcept (← read f)).imports
    let expected ← versions different
    unless (← read merge) matches .error "unresolved version slot" do
      throw <| IO.userError "duplicate local requirement keys admitted"
    unless (← versions src) == expected && (← versions runtime) == expected &&
        (← versions complete) == expected && (← versions requirements) == want &&
        (← versions retag) == ["anchor","api"].map (demand · "VERS_2") do
      throw <| IO.userError "occupied-key imports differ from the expected GOT bindings"

    if !(occupied.drop 6).isEmpty then
      let [inside,outside] := occupied.drop 6 | throw <| IO.userError "expected both saved-roster controls"
      let atCalls := fun file => do
        let b ← IO.FS.readBinFile file
        return (← IO.ofExcept (PackageBinding.ElfInput.savedSlotsWith b [0x20000,0x20008]
          (PackageBinding.ElfInput.versionWord b))).map Prod.snd
      unless (← atCalls inside) == [some {},some {}] && (← atCalls outside) == [none,none] do
        throw <| IO.userError "saved GNU slot extent disagrees at an elected relocation"
