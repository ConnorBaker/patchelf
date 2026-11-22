import NoteMemoryView
open Patchelf Elf ClassView StoredNeeded
namespace SourceWindow

def programReads (v : View) := (List.range v.segments.size).flatMap fun i =>
  DormantFrame.slots.map (v.format.program.locate · (v.phBase i))

end SourceWindow
