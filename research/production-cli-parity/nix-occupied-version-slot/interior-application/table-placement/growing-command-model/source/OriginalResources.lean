import OriginalGap
open Patchelf Patchelf.CLI Patchelf.Elf Encoder FileTrailer
open Patchelf.Research.TablePlacement
namespace FixedOrigin

structure Resources (opts : Options) (src text : ByteArray) where
  file : GrowRows.Original src text
  table : TableResources opts.pageSize file.parsed.elf (file.resources.edited opts.forceRpath)
  r : Interval
  q : GapResources src file.parsed.elf table.placed r
  ps : Payloads
  old : pathProgramPayloads src file.parsed.elf = .ok ps
  projection : Payload.collect (encodedFileSize table.placed) (Payload.plannedWindow table.placed) table.placed = .ok ps
  headers : FillGeometry table.placed r.start (r.stop-r.start)
  programs : Payload.ClearPrograms table.placed r.start (r.stop-r.start)

theorem Resources.originalRows (a : Resources opts src text) : RawEffect opts src a.file.parsed.elf text := by
  have ne : (gaps src a.file.parsed.elf).isEmpty = false := by unfold gaps; rw [a.q.single]; rfl
  exact ⟨_,a.ps,GrowRows.replace opts a.file.resources,a.old,ne,
    chosen opts src a.file.parsed.elf (a.file.resources.edited opts.forceRpath) (some src) ne a.old a.table.useful
      (a.q.accepted ((Payload.planned _).trans a.projection) a.headers a.programs)⟩

private def fact (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

def resources (opts : Options) (src text : ByteArray) : Except String (Resources opts src text) := do
  let file ← GrowRows.captureOriginal src text
  let table ← Patchelf.Research.TablePlacement.capture opts.pageSize file.parsed.elf (file.resources.edited opts.forceRpath)
  let ⟨r,q⟩ ← captureGap src file.parsed.elf table.placed
  let ⟨ps,old,new⟩ ← Payload.matching src file.parsed.elf table.placed
  let ⟨h⟩ ← fact (FillGeometry table.placed r.start (r.stop-r.start)) "gap overlaps typed data"
  let ⟨p⟩ ← fact (Payload.ClearPrograms table.placed r.start (r.stop-r.start)) "gap overlaps inspected program"
  return ⟨file,table,r,q,ps,old,(Payload.planned _).symm.trans new,h,p⟩
end FixedOrigin
#print axioms FixedOrigin.Resources.originalRows
