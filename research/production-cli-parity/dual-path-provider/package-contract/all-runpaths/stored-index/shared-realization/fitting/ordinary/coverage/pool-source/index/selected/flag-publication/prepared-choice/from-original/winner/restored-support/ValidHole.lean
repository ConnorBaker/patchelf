import Footprint
import RestoreGrow
open Patchelf Elf FileTrailer
namespace Restored
theorem preserved (g : CopyAt src body r) (ok : Rights body h r)
    (head : Parse.parseHeader body=.ok h) (valid : validateBytes body=.ok ()) :
    validateBytes (patched src body r)=.ok () := by
  have size := patched_size g
  obtain ⟨p,s⟩ := readTables g h ok
  exact RestoreGrow.preserve valid head ((Parse.header_frame size (window (p:=0) (n:=64) g ok.1)).trans head)
    (Nat.le_of_eq size.symm) p s (fun _ mem k => readRow g ok mem k)
end Restored
