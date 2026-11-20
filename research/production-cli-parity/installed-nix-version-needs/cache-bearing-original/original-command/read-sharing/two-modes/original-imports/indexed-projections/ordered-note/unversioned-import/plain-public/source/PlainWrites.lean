import PlainForce
import RewriteEmit
import PrefixWrites
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI ResolutionCache.Phases
namespace PlainForce
def Plan.tagWrites (p : Plan src text e) (mode : Bool) : Words :=
  let tag := if mode then DynTag.rpath else .runpath
  push src.size [] (p.dyn.offset.val+p.i*Layout.dynEntrySize) (Writer.writeU64 tag.encodeU64)

def Plan.window (p : Plan src text e) : Span := ⟨p.strings.offset.val+p.lo,p.hi-p.lo+1⟩

def Plan.writes (p : Plan src text e) (mode : Bool) : Words :=
  let prior := emit src (p.tagWrites mode)
  (p.window,rewritePathRange (p.window.bytes prior) 0 (p.hi-p.lo) text) :: p.tagWrites mode

private theorem whole (file new : ByteArray) (lo n : Nat) (cap : lo+n<file.size) :
    rewritePathRange file lo (lo+n) new =
      emit file [((⟨lo,n+1⟩ : Span), rewritePathRange ((⟨lo,n+1⟩ : Span).bytes file) 0 n new)] := by
  have ready := Research.PathRange.emit_pool file new ⟨0,file.size⟩ lo n (by simp) cap
  simp only [Nat.zero_add] at ready
  have full (b : ByteArray) : (Span.mk 0 b.size).bytes b = b := by simp [Span.bytes]
  have final (b : ByteArray) (ws : Words) : (Span.mk 0 b.size).bytes (emit b ws) = emit b ws := by
    simpa only [emit_size] using full (emit b ws)
  rw [full,final] at ready
  exact ready.symm

attribute [local irreducible] emit rewritePathRange Encoder.splice

theorem Plan.asWrites (p : Plan src text e) (opts : Options) (order : p.lo ≤ p.hi)
    (fits : p.strings.offset.val+p.hi < src.size)
    (same : p.row.tag == (if opts.forceRpath then DynTag.rpath else .runpath) →
      emit src (p.tagWrites opts.forceRpath) = src) :
    p.output opts = emit src (p.writes opts.forceRpath) := by
  let first := emit src (p.tagWrites opts.forceRpath)
  have tag : (if p.row.tag == (if opts.forceRpath then DynTag.rpath else .runpath) then src else
      Encoder.splice src (p.dyn.offset.val+p.i*Layout.dynEntrySize)
        (Writer.writeU64 (if opts.forceRpath then DynTag.rpath else .runpath).encodeU64)) = first := by
    by_cases k : (p.row.tag == (if opts.forceRpath then DynTag.rpath else .runpath)) = true
    · simpa only [if_pos k] using (same k).symm
    · rw [if_neg k]
      unfold first Plan.tagWrites
      rw [emit_push]
      simp only [emit,List.foldr_nil]
  let lo := p.strings.offset.val+p.lo
  let n := p.hi-p.lo
  have cap : lo+n < first.size := by simp only [first,emit_size,lo,n]; omega
  simp only [Plan.output]
  rw [tag,show p.strings.offset.val+p.hi=lo+n by dsimp [lo,n]; omega,whole first text lo n cap]
  rw [emit_join]
  rfl
end PlainForce
