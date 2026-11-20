import SymbolCells
import SectionTableFrame

namespace ElfDenotation.SectionSymbolNames
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles
open SectionVersions SymbolObservation

/-- Coordinates are election evidence; the public name observation contains no addresses. -/
structure Layout where
  order : ByteOrder
  symbolIndex : Nat
  poolIndex : Nat
  offset : Nat
  count : Nat
  poolOffset : Nat
  poolSize : Nat
  symbolAddress : Nat
  poolAddress : Nat

def fromRows (order : ByteOrder) (address : Nat) (rows : List Section) : Except String Layout := do
  let [index] := (List.finRange rows.length).filter (fun i => field rows[i] .kind == 11 && field rows[i] .address == address)
    | throw "requires unique DYNSYM section"
  let row := rows[index]
  require (field row .entrySize == 24 && field row .fileSize % 24 == 0)
    "requires whole ELF64 symbol records"
  let poolIndex := field row .link
  let some pool := rows[poolIndex]? | throw "DYNSYM string link outside SHT"
  require (field pool .kind == 3) "DYNSYM link is not STRTAB"
  return ⟨order,index.val,poolIndex,field row .offset,field row .fileSize/24,
    field pool .offset,field pool .fileSize,field row .address,field pool .address⟩

def selectAt (source : Buffer) (address : Nat) : Except String Layout := do
  let (order,h) ← runtimeHeader source
  fromRows order address (← SectionVersions.readSections source order h)

def read (source : Buffer) (layout : Layout) : Except String (List Cell) :=
  readCells source layout.order layout.poolOffset layout.poolSize layout.offset layout.count

def observeNamesAt (source : Buffer) (address : Nat) : Except String (List RoleCore.Name) := do
  let layout ← selectAt source address
  return (← read source layout).map Cell.semanticName

/-- Successful selection records its actual header, SHT and numeric linked-table election. -/
theorem selected (old : selectAt source address = .ok layout) :
    ∃ order h rows, runtimeHeader source = .ok (order,h) ∧
      SectionVersions.readSections source order h = .ok rows ∧ fromRows order address rows = .ok layout := by
  unfold selectAt at old
  cases head : runtimeHeader source with
  | error e => simp [head,Bind.bind,Except.bind] at old
  | ok pair =>
    rcases pair with ⟨order,h⟩
    cases table : SectionVersions.readSections source order h with
    | error e => simp [head,table,Bind.bind,Except.bind] at old
    | ok rows => exact ⟨order,h,rows,rfl,table,by simpa [head,table,Bind.bind,Except.bind] using old⟩

theorem sections_frame (old : SectionVersions.readSections source order h = .ok rows)
    (grows : source.size ≤ target.size)
    (same : ∀ i, h.shoff.val ≤ i → i < h.shoff.val+h.shnum.val*64 → source.byte i = target.byte i) :
    SectionVersions.readSections target order h = .ok rows := by
  have before := SectionTableFrame.read_table_of_growth old (Nat.le_refl source.size)
  have after := SectionTableFrame.read_table_of_growth old grows
  have equal : (List.range h.shnum.val).map (fun i => SectionTableFrame.row target order (h.shoff.val+i*64)) =
      (List.range h.shnum.val).map (fun i => SectionTableFrame.row source order (h.shoff.val+i*64)) := by
    apply List.map_congr_left
    intro i member
    have hi := List.mem_range.mp member
    unfold SectionTableFrame.row
    congr 1
    funext k
    symm
    apply same
    · omega
    · have := k.isLt
      change k.val < 64 at this
      omega
  rw [equal] at after
  exact after.trans (before.symm.trans old)

/-- Re-election uses the actual decoded header supplied by each emitted runtime read. -/
theorem selectAt_frame
    (sourceHeader : runtimeHeader source = .ok (order,h))
    (targetHeader : runtimeHeader target = .ok (order,h))
    (old : selectAt source address = .ok layout)
    (grows : source.size ≤ target.size)
    (table : ∀ i, h.shoff.val ≤ i → i < h.shoff.val+h.shnum.val*64 → source.byte i = target.byte i) :
    selectAt target address = .ok layout := by
  cases sections : SectionVersions.readSections source order h with
  | error e => simp [selectAt,sourceHeader,sections,Bind.bind,Except.bind] at old
  | ok rows =>
    have fresh := sections_frame sections grows table
    simpa only [selectAt,sourceHeader,targetHeader,sections,fresh,Bind.bind,Except.bind] using old

/-- This is the same indexed election used by the existing runtime-coherent selector. -/
theorem fromRows_of_selected (index : Fin rows.length)
    (chosen : (List.finRange rows.length).filter (fun i =>
      field rows[i] .kind == 11 && field rows[i] .address == address) = [index])
    (valid : (field rows[index] .entrySize == 24 && field rows[index] .fileSize % 24 == 0) = true)
    (linked : rows[field rows[index] .link]? = some pool)
    (kind : (field pool .kind == 3) = true) :
    fromRows order address rows = .ok ⟨order,index.val,field rows[index] .link,
      field rows[index] .offset,field rows[index] .fileSize/24,field pool .offset,
      field pool .fileSize,field rows[index] .address,field pool .address⟩ := by
  simp only [Fin.getElem_fin] at chosen valid linked ⊢
  unfold fromRows
  simp only [Fin.getElem_fin,chosen,valid,linked,kind,require,↓reduceIte,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem observe_of_selected (selected : selectAt source address = .ok layout)
    (cells : read source layout = .ok values) :
    observeNamesAt source address = .ok (values.map Cell.semanticName) := by
  simp [observeNamesAt,selected,cells,Bind.bind,Except.bind,Pure.pure,Except.pure]
end ElfDenotation.SectionSymbolNames
