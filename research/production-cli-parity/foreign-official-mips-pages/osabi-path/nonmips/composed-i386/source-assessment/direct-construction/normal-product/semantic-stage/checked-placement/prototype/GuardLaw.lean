module
public import Guarded
public import Projection
@[expose] public section
open Patchelf Elf ClassView I386Image
namespace PoolAppend.DataCut
theorem guarded_reached (p : Direct.Plan src text tag page) (h : Direct.prepare src text tag page = .ok p) :
    guarded src text tag page = .ok p.out := by
  letI : LawfulBEq ByteArray := byteArrayLawfulBEq
  simp only [guarded, reached h, p.source.viewRead, p.prepared.reference,
    (p.prepared.stage.model p.source).parsed p.sample.frame,p.linked,p.runtime,
    bind,Except.bind,BEq.rfl,Bool.and_self,need,if_true,pure,Except.pure]
  change I386Image.finishSegments _ _ _ _ _ = _
  rw [Model.finishSegments_ok _ _ _ p.segments]
  have rel : retainRuntimeRelocations src p.out = .ok () := p.sample.retained
  rw [rel]
end PoolAppend.DataCut
