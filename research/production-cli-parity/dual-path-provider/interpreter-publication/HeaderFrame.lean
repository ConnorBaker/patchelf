import WireFrame
import Patchelf.Elf.ByteRoundtrip

open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace InterpreterWire
private theorem headerOf {src : ByteArray} {e : ElfFile} (h : parseImage src=.ok e) :
    Parse.parseHeader src=.ok e.header := by
  cases read : Parse.parseHeader src with
  | error why => simp [parseImage,read,bind,Except.bind] at h
  | ok a => simp [parseImage,read,pure,Except.pure,bind,Except.bind] at h; subst e; exact rfl

theorem header {src : ByteArray} {ws : Words} {before after : ElfFile}
    (original : parseImage src=.ok before) (read : parseImage (emit src ws)=.ok after)
    (license : Licensed src ws [⟨0,64⟩]) : after.header=before.header := by
  have old := parseHeader_byte_facts _ _ (headerOf original)
  have fresh := parseHeader_byte_facts _ _ (headerOf read)
  have a := old.2.2.2.2.2.2.2
  have b := fresh.2.2.2.2.2.2.2
  rw [a,b,decodeHeader_eq_slice,decodeHeader_eq_slice src]
  have kept := emit_read license (List.mem_singleton_self (Span.mk 0 64))
  change (emit src ws).extract 0 64 = src.extract 0 64 at kept
  congr 1
end InterpreterWire
#print axioms InterpreterWire.header
