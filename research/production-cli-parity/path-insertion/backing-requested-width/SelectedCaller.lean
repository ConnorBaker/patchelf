import Patchelf.Elf.StoredNeeded
import Eq
namespace Patchelf.Elf.StoredNeeded
open ClassView
def selectBy (candidate : View → Nat → (Nat → Slot → Nat) → Nat → Nat → Except String Span) (size : Nat) : Q ((Format × List Site) × Option Span) := do
  let (v,program,sectionRow) ← tables size
  let f := v.format
  let di ← liftE (uniqueIndex v.segments (·.kind == 2) "PT_DYNAMIC")
  let ph := program di
  let backing := fun va n => liftE (candidate v size program va n)
  let dyn ← backing (ph .address) (ph .fileSize)
  guardQ (dyn.pos == ph .offset && dyn.len%f.dynamic.size == 0) "invalid PT_DYNAMIC file backing"
  let rows ← dynamicRows f dyn.pos (dyn.len/f.dynamic.size)
  let active := (rows.length+1)*f.dynamic.size
  let owns := fun (s : ClassView.Section) => s.kind == 6 && s.addr == ph .address && s.file.pos == dyn.pos
  let exact := fun s => owns s && s.file.len == dyn.len
  -- Keep the former election when present; otherwise require a single matching live prefix.
  let sameExtent := v.sections.any exact
  let si ← liftE (uniqueIndex v.sections (fun s => if sameExtent then exact s else owns s && active ≤ s.file.len)
    "SHT_DYNAMIC active prefix")
  let some sh := v.sections[si]? | fail "missing selected SHT_DYNAMIC"
  guardQ (active ≤ dyn.len && active ≤ sh.file.len) "DYNAMIC active prefix exceeds declaration"
  let linked := fun (i : Nat) => do
    let some sec := v.sections[i]? | fail "missing owner"
    let some pool := v.sections[sec.link]? | fail "missing linked pool"
    guardQ (pool.kind == 3 && pool.file.within size) "invalid linked string table"
    return (⟨← fetch pool.file⟩ : StringTable)
  let ds ← linked si
  let coord : Nat → Q Nat := fun tag => do
    let [(_,s)] := rows.filter (fun r => r.1 == tag) | fail "missing or duplicate DYNAMIC coordinate"
    scalar f s
  let rt : StringTable := ⟨← fetch (← backing (← coord 5) (← coord 10))⟩
  let needed := rows.filterMap fun (t,s) => if t == 1 then some (⟨false,s,rt,ds⟩ : Site) else none
  if rows.any (fun r => r.1 == 0x6fffffff || r.1 == 0x6ffffffe) then
    let va ← coord 0x6ffffffe
    let count ← coord 0x6fffffff
    let vi ← liftE (uniqueIndex v.sections (fun s => s.kind == 0x6ffffffe && s.addr == va) "runtime-associated VERNEED")
    let some ver := v.sections[vi]? | fail "missing version table"
    guardQ (ver.file == (← backing va ver.file.len) && count > 0 && count ≤ ver.file.len/16 &&
      count == sectionRow vi .info) "inconsistent version need extent"
    let vs ← linked vi
    let files ← versions f ver.file ver.file.pos count
    return ((f,needed ++ files.map (fun s => ⟨true,s,rt,vs⟩)),some ver.file)
  return ((f,needed),none)

theorem select_equivalent (size : Nat) : selectBy View.backingWith754 size = select size := by
  have h : View.backingWith754 = View.backingWith := by
    funext v n fields va width
    exact backingWith_equivalent v n fields va width
  rw [h]
  rfl
def requirements754 (size : Nat) : Q ((Format × List Site) × VersionRequirements) := do
  let ((f,ss),extent) ← selectBy View.backingWith754 size
  let some body := extent | return ((f,ss),[])
  return ((f,ss),← (ss.filter (·.version)).mapM (requirement f body))

theorem requirements_equivalent (size : Nat) : requirements754 size = requirements size := by
  unfold requirements754 requirements
  rw [select_equivalent]
  rfl

def interpret754 (file : ByteArray) : Except String (List Value × VersionRequirements) := do
  let (((f,sites),aux),_) ← (requirements754 file.size).run file
  return (← sites.mapM fun s => decode f s (s.word.bytes file),aux)

theorem interpret_equivalent (file : ByteArray) : interpret754 file = interpret file := by
  unfold interpret754 interpret
  rw [requirements_equivalent]

end Patchelf.Elf.StoredNeeded
