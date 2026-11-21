import ModeCapture
import NoteFrameCapture

open Patchelf.Elf ClassView StoredNeeded
namespace CacheMode

def named (v : View) (file : ByteArray) : Except String ByteArray := do
  let sec ← v.section file ".note.nixos.ldcache"
  need (sec.kind == 7) "expected named SHT_NOTE"
  return sec.file.bytes file

private def mark (x : Except String α) : Except String {y // x=.ok y} :=
  match x with | .ok y => .ok ⟨y,rfl⟩ | .error e => .error e

def nominal (s : ModeWitness.Source src text tag) :
    Except String {b // named s.v src = .ok b ∧ named s.v (emit src s.ws) = .ok b} := do
  match found : s.v.sections[s.v.names]? with
  | none => throw "missing section names"
  | some ns => do
    let ⟨sec,secRead⟩ ← mark (s.v.section src ".note.nixos.ldcache")
    if hk : sec.kind = 7 then
      if h : Licensed src s.ws [ns.file,sec.file] then
        have same : s.v.section (emit src s.ws) ".note.nixos.ldcache" = .ok sec := by
          rw [← secRead]
          simp only [View.section,found,emit_read h (by simp : ns.file∈[ns.file,sec.file])]
        have bytes := emit_read h (by simp : sec.file∈[ns.file,sec.file])
        return ⟨sec.file.bytes src, by simp [named,secRead,hk,need,Bind.bind,Except.bind,pure,Except.pure],
          by simp [named,same,hk,need,bytes,Bind.bind,Except.bind,pure,Except.pure]⟩
      throw "mode writes the named note or its names"
    throw "expected named SHT_NOTE"

set_option maxHeartbeats 2000000 in
structure Evidence (src text : ByteArray) (tag : Nat) where
  mode : ModeWitness.Source src text tag
  pages : ModeVirtual.Capture mode
  namedNote : {b : ByteArray // named mode.v src = .ok b ∧ named mode.v (emit src mode.ws) = .ok b}
  opened : {ns : RoleNotes // roleNotes src=.ok ns ∧ roleNotes (emit src mode.ws)=.ok ns}

def acquire (src text : ByteArray) (tag : Nat) : Except String (Evidence src text tag) := do
  let s ← ModeWitness.acquire src text tag
  return ⟨s,← ModeVirtual.capture s,← nominal s,← NoteSelectors.capture src s.ws⟩

end CacheMode
#print axioms CacheMode.acquire
