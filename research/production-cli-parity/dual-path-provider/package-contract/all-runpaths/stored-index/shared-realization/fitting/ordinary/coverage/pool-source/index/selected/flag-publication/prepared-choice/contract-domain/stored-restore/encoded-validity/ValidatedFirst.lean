import LayoutCommit
import EncodedValidity
open Patchelf Elf ClassView Encoder CLI
namespace LayoutValidity

attribute [local irreducible] encodeEditWith StoredPolicy.grownFile requirePathPool
  Adapter.ofElfFile FileTrailer.split exclusiveSlotAt? ShrinkPath.occurrences
  StringTable.lookup replaceMultiplePathsBytes
private theorem holeSource {e : ElfFile}
    (h : (StoredPolicy.sourceLayout src raw e).map (fun q => q.val.1)=.ok out) :
    ((FileTrailer.split src e).holes.filter (FileTrailer.hasData src)).isEmpty=true := by
  cases val : StoredPolicy.sourceLayout src raw e with
  | error why => simp [val,Except.map] at h
  | ok w =>
    unfold StoredPolicy.sourceLayout at val
    simp only [Bind.bind,Except.bind] at val
    repeat' first | contradiction | split at val
    rename_i evidence _
    exact evidence.down.2.2.2.2.2.1

/-- Validation from the independently elected, pre-encoding typed table. -/
def fromTable (t : ElfFile) : Except String (PLift (validateBytes (encodeBody t)=.ok ())) := do
  let ⟨valid⟩ ← I386Image.demand t.IsValid "planned typed validity"
  let ⟨coherent⟩ ← I386Image.demand t.dynStrszCoherent "planned string table size"
  let ⟨apart⟩ ← I386Image.demand t.spliceRegionsDisjoint "planned write separation"
  let ⟨pre⟩ ← VersionSupport.MovedParse.encoding? t (syncDtStrszInFile_eq_id t coherent) apart
  let ⟨i,d,c,l⟩ ← I386Image.demand
    (t.ptInterpAgreement ∧ t.ptDynamicAgreement ∧ t.segmentCongruence ∧ t.sectionFileInSomePtLoad)
    "planned segment agreements or allocated backing"
  return ⟨encoded t valid pre i d c l⟩

abbrev Checked (src raw : ByteArray) (e : ElfFile) :=
  {q : LayoutOS.Qualified src raw e // validateBytes (encodeBody q.table)=.ok ()}

/-- Elect the public table once. A failed OS observation remains a distinct refusal. -/
def fromOriginal (src raw : ByteArray) (e : ElfFile) : Except String (Checked src raw e) := do
  let q ← LayoutOS.fromOriginal src raw e
  let ⟨wire⟩ ← fromTable q.table
  return ⟨q,wire⟩

private theorem different {f : α → Except ε α} (old : (f a).isOk=false) (fresh : f b=.ok b) : b≠a := by
  rintro rfl
  rw [fresh] at old
  contradiction

/-- Ordinary file commitment, including the existing independent OS outcome. -/
def first {pe : ParsedElf} (q : Checked src raw pe.elf) :=
  fun s dest file opts input cls little machine shape original unchanged whole rights single skip
    registered force checked =>
    q.val.first s dest file opts input cls little machine shape original unchanged whole rights single
      skip registered force (different (f := MappedPathSet.check src s raw opts.forceRpath) unchanged checked)
      (Or.inl (holeSource q.val.election)) checked (by rw [q.property]; rfl)

end LayoutValidity
#print axioms LayoutValidity.first
