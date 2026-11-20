import RoleLaw
import NoteFrameCapture
namespace Patchelf.Elf.ClassView.NoteSelectors

def checked (src : ByteArray) (ws : StoredNeeded.Words) : Except String {ns : RoleNotes //
    roleNotes src = .ok ns ∧ (NoteFrame.byUse ns).check (StoredNeeded.emit src ws) = .ok ()} := do
  let ⟨ns,source,target⟩ ← capture src ws
  return ⟨ns,source,RoleLaw.checked.mpr target⟩

end Patchelf.Elf.ClassView.NoteSelectors
#print axioms Patchelf.Elf.ClassView.NoteSelectors.checked
