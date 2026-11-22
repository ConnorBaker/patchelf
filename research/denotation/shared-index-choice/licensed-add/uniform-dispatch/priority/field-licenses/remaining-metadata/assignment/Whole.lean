import AnySuccess
open Patchelf Elf ClassView StoredNeeded BootstrapPrefix

/-- The same licensed assignment retains the supplied spans in every successful published prefix image.
    The original prefix has no extension; tail reads are relative to its padded initial file. -/
theorem BootstrapPrefix.Assignment.finish_keeps (p : BootstrapPrefix.Assignment)
    (src out : ByteArray) (watched reads : List Span)
    (licensed : Licensed (padded src p.extra) p.words reads) (done : p.finish src watched=.ok out)
    (h : span ∈ reads) : span.bytes out = span.bytes (padded src p.extra) := by
  rw [p.finish_output src watched done]
  exact emit_read licensed h
