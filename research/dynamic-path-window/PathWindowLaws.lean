import DynamicPrefixTransport
namespace ElfDenotation.NameOnly.RuntimeCore
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedDocument
open DirectSpecification JointOperationSpecification UsefulConstruction

def fileWord (b : Buffer) (order : ByteOrder) (offset : Nat) : Except String Nat := do
  let bytes ← ((GrowRead.readSpan (⟨offset⟩ : Span 8)).run b).value
  return (scalar64 order bytes).toNat

def fileTag (b : Buffer) (order : ByteOrder) (offset : Nat) : Except String Nat := do
  let row ← ((Schema.readRow order (dynamic .elf64) offset).run b).value
  return row.1.val

/-- Advance by one actual ELF64 DYNAMIC row: the remaining computation, including
its bounded stop read and errors, is exactly the original recursive tail. -/
theorem leading_path_tail (source : Buffer) (order : ByteOrder) (offset fuel : Nat)
    (head : Dynamic)
    (first : ((Schema.readRow order (dynamic .elf64) offset).run source).value = .ok head)
    (path : head.1.val = 15 ∨ head.1.val = 29) :
    dynamicPrefix source order offset (fuel+1) = (do
      let tail ← dynamicPrefix source order (offset+16) fuel
      pure (head::tail)) := by
  have nonzero : (head.1.val == 0) = false := by rcases path with h | h <;> simp [h]
  simp only [dynamicPrefix,first,Bind.bind,Except.bind,nonzero,Bool.false_eq_true,↓reduceIte]
  rfl
private theorem prefix_no_runpath (walked : dynamicPrefix source order offset fuel = .ok rows)
    (absent : ∀ row ∈ rows, row.1.val ≠ 29) : fileTag source order offset ≠ .ok 29 := by
  intro tagRead
  cases fuel with
  | zero => simp [dynamicPrefix] at walked
  | succ fuel =>
    cases raw : ((Schema.readRow order (dynamic .elf64) offset).run source).value with
    | error message => simp [fileTag,raw,Bind.bind,Except.bind] at tagRead
    | ok head =>
      have tag : head.1.val = 29 := by simpa [fileTag,raw,Bind.bind,Except.bind,Pure.pure,Except.pure] using tagRead
      cases tailRead : dynamicPrefix source order (offset+rowSize (dynamic .elf64)) fuel with
      | error message => simp [dynamicPrefix,raw,tag,tailRead,Bind.bind,Except.bind] at walked
      | ok tail =>
        have same : head::tail = rows := by
          simpa [dynamicPrefix,raw,tag,tailRead,Bind.bind,Except.bind,Pure.pure,Except.pure] using walked
        exact absent head (by rw [← same]; simp) tag

/-- Actual successful boundary interpretation plus removal meaning excludes RUNPATH
at the selected PT_DYNAMIC FILE root, without assuming an external root observer. -/
theorem removeMeaning_fileTag (before : DirectBoundary.Boundary source)
    (after : DirectBoundary.Boundary target) (removed : RemoveMeaning before after) :
    fileTag target after.image.order after.image.layout.program.offset.val ≠ .ok 29 := by
  obtain ⟨extent,_,offset,walked,_⟩ := source_dynamic_extent after
  rw [offset] at walked
  apply prefix_no_runpath walked
  intro row member tag
  rw [← NeededSourceFacts.entry_rows after] at member
  obtain ⟨entry,entryMember,same⟩ := List.mem_map.mp member
  have meaningMember : entryMeaning entry ∈ entriesMeaning after.image := List.mem_map.mpr ⟨entry,entryMember,rfl⟩
  rw [removed.1] at meaningMember
  have filtered := (List.mem_filter.mp meaningMember).2
  have meaningTag : (entryMeaning entry).tag = 29 := by
    change entry.row.1.val = 29
    rw [same]
    exact tag
  simp [meaningTag] at filtered
/-- Under the elected GOT and two retained RX projections, removing RUNPATH
requires losing at least one old alias. The mapping uses the selected *whole*
PT_DYNAMIC extent read by the actual interpreter. No separate short-map premise. -/
theorem removal_requires_separate_backing (before : DirectBoundary.Boundary source)
    (after : DirectBoundary.Boundary target) (removed : RemoveMeaning before after)
    (gotNamesRoot : fileWord target after.image.order got = .ok after.image.layout.program.address.val)
    (rxRetainsRoot : fileWord target after.image.order rxGot = .ok oldRoot)
    (rxRetainsTag : fileTag target after.image.order rxTable = .ok 29) :
    got ≠ rxGot ∨ mapped (segments after.image.programs) oldRoot
      after.image.layout.program.fileSize.val ≠ .ok rxTable := by
  by_cases h : got = rxGot
  · right
    subst got
    rw [rxRetainsRoot] at gotNamesRoot
    have root := Except.ok.inj gotNamesRoot
    rw [root]
    obtain ⟨extent,readExtent,location,_,_⟩ := source_dynamic_extent after
    have fields := RoleCore.mapExtent_fields readExtent
    have selected := extent.mapping
    rw [fields.1,fields.2,location] at selected
    rw [selected]
    intro same
    have sameOffset := Except.ok.inj same
    apply removeMeaning_fileTag before after removed
    simpa [sameOffset] using rxRetainsTag
  · exact Or.inl h
end ElfDenotation.NameOnly.RuntimeCore
