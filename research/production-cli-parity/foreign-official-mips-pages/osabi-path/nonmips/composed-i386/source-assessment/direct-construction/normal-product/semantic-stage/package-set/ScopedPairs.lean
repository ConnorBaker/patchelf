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

/-- Assign OSABI and replace each role's path while preserving its ordered nonpath
    names. The raw request determines absence or presence before projecting its first NUL. -/
structure PackageSet (src out text : ByteArray) (force : Bool) (code : UInt8) : Prop where
  abi : out[7]? = some code
  roles : ∃ old fresh : List I386Process.Refs,
    (do (← view src).stringRoles src pathStringTag) = Except.ok old ∧
    (do (← view out).stringRoles out pathStringTag) = Except.ok fresh ∧
    old.length = fresh.length ∧ ∀ pair ∈ old.zip fresh,
      I386Process.retained pair.2 = I386Process.retained pair.1 ∧
      I386Process.paths pair.2 = I386Process.wanted pair.1 (if force then 15 else 29) text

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

/-- A client chooses a retained observation, or a conjunction of them. This
    choice is erased. It does not select a different file layout. -/
structure Scope where
  law : ByteArray → ByteArray → Prop
  project : ∀ {src out}, Observations src out → law src out

def Scope.requestOnly : Scope := ⟨fun _ _ => True, fun _ => True.intro⟩
def Scope.all : Scope := ⟨Observations, id⟩

structure Published (src out : ByteArray) (text : String) (linux force : Bool) (scope : Scope) : Prop where
  request : PackageSet src out text.toUTF8 force (if linux then 3 else 0)
  observe : scope.law src out
  action : ∀ {dest file : String}, Names text dest file → ∀ order,
    I386Process.Action src out text (if linux then "Linux" else "SYSV") dest file force order

theorem Published.select {linux force : Bool} (h : Published src out text linux force Scope.all) (scope : Scope) :
    Published src out text linux force scope := ⟨h.request,scope.project h.observe,h.action⟩

private theorem OriginalMeaning.published
    {text : String} {linux force : Bool} (m : OriginalMeaning src text.toUTF8 force (if linux then 3 else 0) out) :
    Published src out text linux force Scope.all where
  request := ⟨m.meaning.abi, m.meaning.oldRoles,m.meaning.newRoles,
    by simp only [m.seen,bind,Except.bind,m.meaning.originalRows],
    by simp only [m.meaning.read,bind,Except.bind,m.meaning.finalRows],m.meaning.count,m.meaning.each⟩
  observe := ⟨m.meaning.importValues,m.meaning.objects,m.meaning.os,m.meaning.cache,
    m.meaning.relocations,m.before,m.meaning.final,m.seen,m.meaning.read,m.meaning.segments⟩
  action := by
    intro dest file n
    cases linux
    · exact I386Process.process (abi := OsAbi.ofByte 0) m.realization n sysvChars.1 sysvChars.2 sysv
    · exact I386Process.process (abi := OsAbi.ofByte 3) m.realization n linuxChars.1 linuxChars.2 GroupDispatch.linux

def mainCommand (src : ByteArray) (text : String) (linux force : Bool) (scope := Scope.requestOnly) :
    Except String {out // Published src out text linux force scope} := do
  let result ← qualified src text.toUTF8 force (if linux then 3 else 0)
  return ⟨result.val, result.property.elim (·.published.select scope)⟩

theorem sameQualification (src : ByteArray) (text : String) (linux force : Bool) (scope := Scope.requestOnly) :
    Subtype.val <$> mainCommand src text linux force scope =
      Subtype.val <$> qualified src text.toUTF8 force (if linux then 3 else 0) := by
  unfold mainCommand
  cases h : qualified src text.toUTF8 force (if linux then 3 else 0) <;> rfl
end I386Construction
#print axioms I386Construction.mainCommand
