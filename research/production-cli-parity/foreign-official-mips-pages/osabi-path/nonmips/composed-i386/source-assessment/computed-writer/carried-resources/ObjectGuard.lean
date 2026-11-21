import AcquiredValues
import StageModel
open Patchelf Elf CLI PoolAppend
namespace I386Object
def enrolled (orig : ByteArray) (o : Source staged text) (q : Prepared o tag page)
    (s : Sample (q.stage.model o) (rows:=q.rows o)) :
    Except String {vs // i386PathObjects orig=.ok vs ∧ i386PathObjects (q.stage.model o).out=.ok vs} :=
  acquire orig (q.stage.model o) s.frame s.geometry
end I386Object
#print axioms I386Object.enrolled
