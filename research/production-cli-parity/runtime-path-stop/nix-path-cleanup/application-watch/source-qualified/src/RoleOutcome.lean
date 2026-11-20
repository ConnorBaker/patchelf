import Patchelf.Elf.MappedPathSet
namespace Patchelf.Research.RoleOutcome
open Elf Elf.ClassView MappedPathSet
abbrev Rows := Array (Nat × Nat)

def policy (rows : Rows) (refs : PathStrings) : Rows :=
  rows.filterMap fun (tag,value) =>
    if [5,10].contains tag || refs.any (fun string => string.1 == tag) then none
    else some (tag, if [3,4,6,7,12,13,17,23,25,26,32,34,36,
      0x6ffffef5,0x6ffffff0,0x6ffffffc,0x6ffffffe].contains tag then 0 else value)

def left (text : ByteArray) (force : Bool) (rows : Rows) (refs : PathStrings) :=
  (refs.filter (fun r => !pathTag r.1) ++
    (if text.isEmpty && (paths refs).isEmpty then #[] else #[(if force then 15 else 29,some text)]),policy rows refs)
def right (rows : Rows) (refs : PathStrings) :=
  (refs.filter (fun r => !pathTag r.1) ++ paths refs,policy rows refs)

abbrev Link (f : Rows → PathStrings → α) (s : PathNameSource) :=
  s.linked.map fun r => f r.rows r.strings
abbrev World (f : Rows → PathStrings → α) (s : PathNameSource) :=
  s.worlds.map fun (p,rs) => (p,rs.map (fun (r : PathNameRole) => (r.symbols,f r.rows r.strings)))

private theorem map_world {f g : Rows → PathStrings → α} {a b : PathNameSource}
    (eq : World f a = World g b) (k : DeclaredSymbolNames × α → β) :
    a.worlds.map (fun (p,rs) => (p,rs.map fun (r : PathNameRole) => k (r.symbols,f r.rows r.strings))) =
    b.worlds.map (fun (p,rs) => (p,rs.map fun (r : PathNameRole) => k (r.symbols,g r.rows r.strings))) := by
  simpa [Function.comp_def,List.map_map] using
    congrArg (List.map (fun (x : Nat × List (DeclaredSymbolNames × α)) => (x.1,x.2.map k))) eq

theorem effects (s : a.symbols = b.symbols) (l : Link (left text force) a = Link right b)
    (w : World (left text force) a = World right b) :
    normalize b.meaning = setMeaning a.meaning text force ∧ policies b = policies a := by
  have ltext := congrArg (Array.map Prod.fst) l
  have lnum := congrArg (Array.map Prod.snd) l
  have wsym := map_world w Prod.fst
  have wtext := map_world w (fun x => x.2.1)
  have wnum := map_world w (fun x => x.2.2)
  simp only [Array.map_map,Function.comp_def] at ltext lnum
  constructor
  · unfold normalize setMeaning mapStrings PathNameSource.meaning
    simp only [Array.map_map,List.map_map,Function.comp_def]
    congr 1
    · exact Prod.ext s.symm wsym.symm
    · exact ltext.symm
    · exact wtext.symm
  · exact Prod.ext lnum.symm wnum.symm
end Patchelf.Research.RoleOutcome
