import Patchelf.CLI
import Patchelf.Elf.MappedPathSet
open Patchelf Patchelf.Elf ClassView MappedPathSet

/-- One shared scalar can keep its old value, or take an encodable number accepted by every pool. -/
theorem commonIndex (sites : Array PathIndex) (goals : Array ByteArray) (s : PathIndex) :
    (PathIndex.choose sites text s goals).isSome ↔
    PathIndex.fits sites text s.field s.old goals ∨
      ∃ i < min s.pool.bytes.size (256^s.field.len), PathIndex.fits sites text s.field i goals := by
  by_cases h : PathIndex.fits sites text s.field s.old goals = true <;>
    simp [PathIndex.choose,h,List.find?_isSome]

def request (refs : PathStrings) (arg : ByteArray) : ByteArray :=
  CLI.appendPathComponent ((ShrinkPath.occurrences refs Prod.fst Prod.snd).1.join.getD {}) arg

def realize (src arg : ByteArray) : Except String (ByteArray × Nat × Nat) := do
  let some s ← pathNameSource src | throw "missing source roles"
  let roles := s.linked.toList ++ s.worlds.flatMap Prod.snd
  need (roles.all fun role => (paths role.strings).size == 1 &&
    (ShrinkPath.occurrences role.strings Prod.fst Prod.snd).1.join.isSome) "expected one readable path per role"
  let goals := (roles.map fun role => request role.strings arg).toArray
  let p ← prepare src s 29
  let some first := p.sites[0]? | throw "no site"
  need (p.sites.size == goals.size && p.sites.all (fun site => site.field == first.field)) "expected one physical word"
  let some (out,i) ← assignPathIndices p.format src {} p.sites first.field first.old
    (fun _ => true) p.fixed p.reads goals | throw "no common stored index"
  let some t ← pathNameSource out | throw "missing fresh roles"
  let expected := mapStrings (fun refs =>
    let observed := observePathRole refs
    observed.retained ++ [(29,some (request refs arg))]) s.meaning
  need (normalize t.meaning == expected) "fresh per-role path or retained names disagree"
  need (policies t == policies s) "policy changed"
  retainChanged src out
  PathVersionNeeds.check src s out t
  return (out,i,goals.size)

def main (args : List String) : IO UInt32 := do
  let [src,dst] := args | return 2
  match realize (← IO.FS.readBinFile src) "x".toUTF8 with
  | .error msg => IO.eprintln msg; return 1
  | .ok (out,i,roles) =>
    IO.FS.writeBinFile dst out
    IO.println s!"index={i} roles={roles}"
    return 0
