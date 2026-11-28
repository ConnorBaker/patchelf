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

/-- One zero-initialized glibc l_versions slot. NULL and an empty ELF name remain distinct. -/
structure Slot where
  hash : Nat := 0
  name : Option ByteArray := none
  owner : Option ByteArray := none
  hidden : Bool := false
  deriving BEq

def requirement (other hash : Nat) (owner name : ByteArray) : Nat × (Slot → Slot) :=
  (other % 32768, fun _ => ⟨hash, some name, some owner, other.testBit 15⟩)

def definition (index flags hash : Nat) (name : ByteArray) : Nat × (Slot → Slot) :=
  (index % 32768, fun s => if flags.testBit 0 then s else {s with hash, name := some name, owner := none})

/-- Supply decoded requirements in traversal order followed by definitions with their primary names.
This models a reached slot after successful startup checks. The caller still elects the slot for
each import and export and preserves any independently observed raw words.
[glibc table initialization](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-version.c#L274-L351) -/
def atSlot (k : Nat) (events : List (Nat × (Slot → Slot))) : Slot :=
  ((events.filter (·.1 == k)).map Prod.snd).foldl (fun s f => f s) {}

theorem sameSlot (e : Nat → Nat) (he : Function.Injective e) (k : Nat) (events : List (Nat × (Slot → Slot))) :
    atSlot (e k) (events.map (Prod.map e id)) = atSlot k events := by
  unfold atSlot
  rw [sameDemand e (fun h => he h)]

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
    let [src,retag,merge,requirements,runtime,complete] := occupied |
      throw <| IO.userError "expected six occupied-key comparisons"
    let versions := fun f => do return (← IO.ofExcept (← read f)).imports
    let expected ← versions different
    unless (← read merge) matches .error "unresolved version slot" do
      throw <| IO.userError "duplicate local requirement keys admitted"
    unless (← versions src) == expected && (← versions runtime) == expected &&
        (← versions complete) == expected && (← versions requirements) == want &&
        (← versions retag) == ["anchor","api"].map (demand · "VERS_2") do
      throw <| IO.userError "occupied-key imports differ from the expected GOT bindings"
