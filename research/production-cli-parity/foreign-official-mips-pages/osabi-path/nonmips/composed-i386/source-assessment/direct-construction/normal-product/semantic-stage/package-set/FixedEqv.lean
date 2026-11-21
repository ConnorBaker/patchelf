import Qualified
import I386Process
open Patchelf Elf StoredNeeded CLI ClassView ClassLiteral GroupDispatch I386Image
namespace I386Construction

private def OriginalMeaning.realization (m : OriginalMeaning src text force code out) :
    I386Process.Realization src text out force code where
  original := m.before
  finalView := m.meaning.final
  staged := m.staged
  elf32 := m.elf32
  little := m.little
  machine := m.machine
  originalRead := m.seen
  stage := m.header
  edit := m.meaning.construction
  imports := m.meaning.imports
  cache := Or.inr m.meaning.cache
  abi := m.meaning.abi
  objects := m.meaning.objects
  relocs := m.meaning.relocations
  os := m.meaning.os
  names := m.names
  finalRead := m.meaning.read
  before := m.meaning.oldRoles
  after := m.meaning.newRoles
  readBefore := m.meaning.originalRows
  readAfter := m.meaning.finalRows
  count := m.meaning.count
  each := m.meaning.each

/-- Compare every role in order, including role cardinality. -/
def roleSet (tag : Nat) (text : ByteArray) (old fresh : List I386Process.Refs) :=
  old.isEqv fresh fun a b => I386Process.retained b == I386Process.retained a &&
    I386Process.paths b == I386Process.wanted a tag text

private theorem roleSet_of_pairs (len : old.length=fresh.length)
    (each : ∀ pair ∈ old.zip fresh, I386Process.retained pair.2 = I386Process.retained pair.1 ∧
      I386Process.paths pair.2 = I386Process.wanted pair.1 tag text) : roleSet tag text old fresh=true := by
  letI : LawfulBEq ByteArray := byteArrayLawfulBEq
  rw [roleSet,List.isEqv_eq_decide,dif_pos len, decide_eq_true_eq]
  intro i hi
  have bound : i < (old.zip fresh).length := by simpa [List.length_zip,len] using (len ▸ hi : i<fresh.length)
  obtain ⟨keep,set⟩ := each _ (List.getElem_mem bound)
  simp only [List.getElem_zip] at keep set
  simp [keep,set]

/-- Assign OSABI and replace each role's path while preserving its ordered nonpath
    names. The raw request determines absence or presence before projecting its first NUL. -/
structure PackageSet (src out text : ByteArray) (force : Bool) (code : UInt8) : Prop where
  abi : out[7]? = some code
  roles : ∃ old fresh : List I386Process.Refs,
    (do (← view src).stringRoles src pathStringTag) = Except.ok old ∧
    (do (← view out).stringRoles out pathStringTag) = Except.ok fresh ∧
    roleSet (if force then 15 else 29) text old fresh = true

/-- Independently project only the retained observations a client consumes. -/
structure Observations (src out : ByteArray) : Prop where
  imports : ∃ vals, i386Imports src=.ok vals ∧ i386Imports out=.ok vals
  objects : ∃ vals, i386PathObjects src=.ok vals ∧ i386PathObjects out=.ok vals
  os : ∃ a b, osPathPayloads src=.ok a ∧ osPathPayloads out=.ok b ∧ (a==b)=true
  cache : (∃ s, (noRuntimeCache src.size).run src=.ok ((),s)) ∧
    ∃ s, (noRuntimeCache out.size).run out=.ok ((),s)
  relocations : retainRuntimeRelocations src out=.ok ()
  segments : ∃ before after, view src=.ok before ∧ view out=.ok after ∧
    ∀ i : Fin before.segments.size, finishKind before.segments[i]=true →
      ∃ target, after.segments[i.val]?=some target ∧ target.file.bytes out=before.segments[i].file.bytes src

structure Published (src out : ByteArray) (text : String) (linux force : Bool) : Prop where
  package : PackageSet src out text.toUTF8 force (if linux then 3 else 0)
  retained : Observations src out
  action : ∀ {dest file : String}, Names text dest file → ∀ order,
    I386Process.Action src out text (if linux then "Linux" else "SYSV") dest file force order

private theorem OriginalMeaning.published
    {text : String} {linux force : Bool} (m : OriginalMeaning src text.toUTF8 force (if linux then 3 else 0) out) :
    Published src out text linux force where
  package := ⟨m.meaning.abi, m.meaning.oldRoles,m.meaning.newRoles,
    by simp only [m.seen,bind,Except.bind,m.meaning.originalRows],
    by simp only [m.meaning.read,bind,Except.bind,m.meaning.finalRows],roleSet_of_pairs m.meaning.count m.meaning.each⟩
  retained := ⟨m.meaning.importValues,m.meaning.objects,m.meaning.os,m.meaning.cache,
    m.meaning.relocations,m.before,m.meaning.final,m.seen,m.meaning.read,m.meaning.segments⟩
  action := by
    intro dest file n
    cases linux
    · exact I386Process.process (abi := OsAbi.ofByte 0) m.realization n sysvChars.1 sysvChars.2 sysv
    · exact I386Process.process (abi := OsAbi.ofByte 3) m.realization n linuxChars.1 linuxChars.2 GroupDispatch.linux

def mainCommand (src : ByteArray) (text : String) (linux force : Bool) :
    Except String {out // Published src out text linux force} := do
  let result ← qualified src text.toUTF8 force (if linux then 3 else 0)
  return ⟨result.val, result.property.elim OriginalMeaning.published⟩

theorem sameQualification (src : ByteArray) (text : String) (linux force : Bool) :
    Subtype.val <$> mainCommand src text linux force =
      Subtype.val <$> qualified src text.toUTF8 force (if linux then 3 else 0) := by
  unfold mainCommand
  cases h : qualified src text.toUTF8 force (if linux then 3 else 0) <;> rfl
end I386Construction
#print axioms I386Construction.mainCommand
