import RouteResources
import OriginalRole
open Patchelf Patchelf.Elf Patchelf.CLI ClassView MappedPathSet Encoder FileTrailer
open OriginalComparison.ForceCLI
namespace FixedOrigin.Normal
structure Core (src text : ByteArray) where
  a : Resources {} src text
  route : Route a
  start : Start (src:=src) (text:=text) a.file.parsed
  view : PlannedView a.table.placed
  os : OS.Resource src a.table.placed a.r.start (a.r.stop-a.r.start) view

abbrev Core.raw (p : Core src text) := encodeBody p.a.table.placed
abbrev Core.out (p : Core src text) := sourceFill src p.a.table.placed p.a.r

def core (src text : ByteArray) : Except String (Core src text) := do
  let a ← resources {} src text
  let route ← Normal.route a
  let start ← Normal.start a
  let view ← readView a.table.placed
  let os ← OS.capture src a.table.placed a.r.start (a.r.stop-a.r.start) view
  return ⟨a,route,start,view,os⟩

theorem Core.literal {text dest file : String} {src : ByteArray} (p : Core src text.toUTF8)
    (beforeFill : Reopened src text.toUTF8 p.raw p.start.s rawRole false)
    (afterFill : Reopened src text.toUTF8 p.out p.start.s finalRole false)
    (lit : Literal text dest file) : Publishes text dest file src p.out false ∧
      pathNameSource p.out = .ok (some finalRole) ∧ normalize finalRole.meaning = setMeaning p.start.s.meaning text.toUTF8 false ∧
      p.out.extract p.a.r.start p.a.r.stop = src.extract p.a.r.start p.a.r.stop := by
  have stop := Nat.add_sub_of_le p.a.q.ordered
  have fit : p.a.r.start+(p.a.r.stop-p.a.r.start) ≤ src.size := by rw [stop]; exact p.a.q.oldFit
  have room : p.a.r.start+(p.a.r.stop-p.a.r.start) ≤ encodedFileSize p.a.table.placed := by rw [stop]; exact p.a.q.clear.1
  obtain ⟨restored,size,window⟩ := p.a.q.exactRestore
  have selected := stored_output p.start.role beforeFill p.a.q.body p.start.cache p.start.runtimeCache p.start.readers
    p.route.raw (p.route.valid.encoded p.a.q.model)
  refine ⟨literal_of p.start.role p.start.file afterFill selected ?_ ?_ restored
    p.start.elected (p.start.goal.trans (congrArg Except.ok afterFill.meaning.symm))
    (p.os.retained fit room (Or.inr rfl)) lit,afterFill.seen,afterFill.meaning,window⟩
  · simpa only [Core.raw,encodeBody_size_eq] using p.route.larger
  · simpa only [Core.raw,encodeBody_size_eq] using size
end FixedOrigin.Normal
#print axioms FixedOrigin.Normal.Core.literal
