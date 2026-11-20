import ModeProducer
import LiteralContract
import OSResource
open Patchelf Patchelf.CLI Patchelf.Elf ClassView MappedPathSet
open OriginalComparison.ForceCLI
namespace FixedOrigin.Normal
set_option linter.unusedSimpArgs false
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

private theorem io_left (x : α) (k : α → IO β) : ((pure x : IO α) >>= k) = k x := rfl
private theorem from_ok (x : α) : IO.ofExcept (Except.ok x : Except String α) = pure x := rfl
attribute [local irreducible] flagRunActions pathNameSource parse validateBytes ClassView.osPathPayloads
  commandSectionNames FileTrailer.restore FileTrailer.split storedMode? ordinaryPathBody PathOccurrences.evidence

structure File (src : ByteArray) (pe : ParsedElf) : Prop where
  parse : Patchelf.Elf.parse src = .ok pe
  names : commandSectionNames pe.elf = .ok ()
  executable : (pe.elf.header.objType != 2 && pe.elf.header.objType != 3) = false
  cls : src[4]? = some 2
  little : src[5]? = some 1
  machine : src[18]? = some 183

theorem preferred_growing {src out raw text : ByteArray} (f : File src pe)
    (s : storedMode? src text pe.elf force = some raw)
    (bounds : src.size < raw.size) (sameSize : out.size = raw.size)
    (restore : FileTrailer.restore src pe.elf (FileTrailer.split src pe.elf) raw = .ok out)
    (dest file : String) (debug : Bool) :
    preferredPathOutput (args text dest #[file] force) (singleOptions dest debug force) src = pure out := by
  have different : (raw == src) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro eq; rw [eq] at bounds; exact (Nat.lt_irrefl _ bounds)
  have noExtra : ¬ (out.size > raw.size + (src.size - (FileTrailer.split src pe.elf).body.size)) := by omega
  have input : ordinaryPathInput (args text dest #[file] force) src = pure pe := by
    unfold ordinaryPathInput
    simp only [f.parse,Except.mapError,IO.ofExcept,io_left,f.names,f.executable,Bool.false_eq_true,if_false]
  have noFlag : (args text dest #[file] force).has "--no-clobber-old-sections" = false := by cases force <;> rfl
  have ne : raw ≠ src := beq_eq_false_iff_ne.mp different
  simp [preferredPathOutput,input,from_ok,io_left,ne,noFlag,show (args text dest #[file] force).pathValue "--set-rpath" = some text from by cases force <;> rfl,
    singleOptions,s,restorePathOutput,different,restore,noExtra]

theorem literal_of {text dest file : String} {src out raw : ByteArray} (a : SourceRole src text.toUTF8 s force)
    (f : File src pe) (read : Reopened src text.toUTF8 out s t force)
    (stored : storedMode? src text.toUTF8 pe.elf force = some raw)
    (bounds : src.size < raw.size) (size : out.size = raw.size)
    (restore : FileTrailer.restore src pe.elf (FileTrailer.split src pe.elf) raw = .ok out)
    (evidence : PathOccurrences.evidence src text.toUTF8 force = .ok (.registered (some s)))
    (requested : PathOccurrences.goal src s text.toUTF8 force = .ok (normalize t.meaning))
    (os : OS.Outcome src out) (lit : Literal text dest file) : Publishes text dest file src out force := by
  rcases lit with ⟨r,p,n,d,h,k,v,j,sw,op⟩
  apply literal text dest file src out force r p n d h k v j sw op
  intro dbg w w' input
  have isNative : (src[4]? == some 1 || src[5]? == some 2) = false := by rw [f.cls,f.little]; rfl
  rw [preferred _ _ _ _ _ _ _ isNative (preferred_growing f stored bounds size restore _ _ _) w w' input]
  have different : src ≠ out := by intro eq; rw [eq,size] at bounds; omega
  have vx : PathVersionNeeds.checkAfter src s out t [] {} = .ok () := by
    simp [PathVersionNeeds.checkAfter, pure,Except.pure,bind,Except.bind,read.version]
  rw [show publishPathOrNeeded (args text.toUTF8 dest #[file] force) (singleOptions dest dbg force)
       ⟨file⟩ src out = _ from publish text.toUTF8 dest #[file] ⟨file⟩ (singleOptions dest dbg force)
       src out s t f.cls f.little f.machine different a.plain evidence a.requested read.seen requested vx read.objects os read.reloc force]
  rfl
end FixedOrigin.Normal
#print axioms FixedOrigin.Normal.literal_of
