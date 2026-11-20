import SplitBodyBytes
import NoteMemoryView
import PrefixWrites
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases
namespace CacheFitImage

theorem erasedPrefix {src : ByteArray} {e : ElfFile} {erase : Words}
    (eb : Licensed (FileTrailer.split src e).body erase []) :
    let body := (FileTrailer.split src e).body
    emit body erase = (emit src erase).extract 0 body.size := by
  let body := (FileTrailer.split src e).body
  obtain ⟨le,bodyEq⟩ := splitBodyBytes src e
  have inside : Fits erase body.size := fun w h => by
    obtain ⟨bound,sz,_⟩ := eb.1 w h
    exact ⟨sz ▸ bound,sz⟩
  exact (congrArg (fun b => emit b erase) bodyEq).trans (emit_prefix _ _ _ le inside)
/-- Both command stages license the very same original read; fitting runs on the erased body. -/
theorem joinedWindows {src : ByteArray} {erase fit : Words} {reads : List Span} {e : ElfFile}
    (join : Licensed src (fit++erase) []) (eb : Licensed (FileTrailer.split src e).body erase [])
    (old : Licensed src erase reads) (clean : Licensed (emit (FileTrailer.split src e).body erase) fit reads) :
    Licensed src (fit++erase) reads := by
  let body := (FileTrailer.split src e).body
  have small := erasedPrefix eb
  refine ⟨join.1,?_⟩
  intro r hr
  obtain ⟨bound,prior⟩ := old.2 r hr
  obtain ⟨_,post⟩ := clean.2 r hr
  refine ⟨bound,?_⟩
  intro w hw j lo hi
  rcases List.mem_append.mp hw with hf | he
  · have before := emit_read (s:=r) old hr
    let ix := w.1.pos+j.val
    have past := congrArg (fun x : ByteArray => x[ix-r.pos]?) before
    have inRead : ix-r.pos < r.pos+r.len-r.pos := by dsimp [ix]; omega
    simp only [Span.bytes,DormantFrame.extract_at _ _ _ _ inRead] at past
    rw [show r.pos+(ix-r.pos)=ix by dsimp [ix]; omega] at past
    have fits := (clean.1 w hf).1
    have sz := (clean.1 w hf).2.1
    have ib : ix < body.size := by dsimp [ix]; simp only [emit_size] at fits; change _ ≤ body.size at fits; omega
    have atBody := post w hf j lo hi
    change (emit body erase)[ix]? = _ at atBody
    rw [small,DormantFrame.extract_at _ _ _ _ (by simpa using ib),Nat.zero_add] at atBody
    exact past.symm.trans atBody
  · exact prior w he j lo hi
end CacheFitImage
#print axioms CacheFitImage.joinedWindows
