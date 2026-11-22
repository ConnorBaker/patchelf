import Patchelf.CLI.Flags
open Patchelf Patchelf.CLI Patchelf.Elf ClassView MappedPathSet StoredNeeded
namespace FrozenElection
open PathIndex
def choose (sites : Array PathIndex) (text : ByteArray) (site : PathIndex) (goals : Array ByteArray := #[]) : Option Nat :=
  let accepts := fun i => fits sites text site.field i goals
  if accepts site.old then some site.old
  else (List.range (min site.pool.bytes.size (256^site.field.len))).find? accepts
def prepare (sites : Array PathIndex) (text : ByteArray) (allowed : PathIndex → Bool) (goals : Array ByteArray) :
    List PathIndex → Except String (Option (List (PathIndex × Nat)))
  | [] => pure (some [])
  | site::rest => do
    let some i := choose sites text site goals | return none
    if site.old != i then
      need (allowed site) "path index overlaps retained data"
    let some tail ← prepare sites text allowed goals rest | return none
    return some ((site,i)::tail)
def planPathIndices (f : Format) (src text : ByteArray) (sites : Array PathIndex)
    (allowed : PathIndex → Bool) (fixed : StoredNeeded.Words := []) (frame : List Span := []) (goals : Array ByteArray := #[]) :
    Except String (Option (List (PathIndex × Nat) × StoredNeeded.Words)) := do
  let some picked ← FrozenElection.prepare sites text allowed goals sites.toList | return none
  let ws := PathIndex.words f picked ++ fixed
  need (decide (StoredNeeded.Licensed src ws frame)) "incompatible shared path-index bytes"
  return some (picked,ws)
def assignPathIndices (f : Format) (src text : ByteArray) (sites : Array PathIndex)
    (linked : Span) (initial : Nat) (allowed : PathIndex → Bool) (fixed : StoredNeeded.Words := []) (frame : List Span := []) (goals : Array ByteArray := #[]) :
    Except String (Option (ByteArray × Nat)) := do
  let some (picked,ws) ← planPathIndices f src text sites allowed fixed frame goals | return none
  return some (StoredNeeded.emit src ws,PathIndex.linkedIndex linked initial picked)
def storedFromPlan (src text : ByteArray) (p : Plan) (goals : Array ByteArray) : Except String ByteArray := do
  need (goals.isEmpty || goals.size == p.sites.size) "missing path request for elected role"
  let some first := p.sites[0]? | throw "missing path index"
  let some (out,_) ← assignPathIndices p.format src text p.sites first.field first.old
    (fun _ => true) p.fixed p.reads goals | throw "requested path absent from an elected pool"
  retainRuntimeRelocations src out
  return out
def storedRoleAppend (a : FlagArgs) (opts : Options) (src : ByteArray) (e : ElfFile)
    (s : PathNameSource) (arg named : ByteArray) : Except String ByteArray := do
  need (!opts.forceRpath && a.flags.isEmpty && a.values.all (fun (k,_) => k == "--add-rpath" || k == "--output") &&
    !arg.isEmpty && !arg.data.contains 0) "expected standalone unforced plain ADD"
  let roles := s.linked.toList ++ s.worlds.flatMap Prod.snd
  let noDefs := fun (q : PathNameSource) => !q.view.sections.any (·.kind == 0x6ffffffd) &&
    !(q.linked.toList ++ q.worlds.flatMap Prod.snd).any (fun r => r.rows.any (fun row => verdefTag row.1))
  need (noDefs s) "local version definitions require a retained spelling reader"
  let old := fun refs : PathStrings => (ShrinkPath.occurrences refs Prod.fst Prod.snd).1.join
  need (roles.all (fun r => (paths r.strings).size == 1 && (old r.strings).isSome)) "requires one readable path per role"
  let append := fun refs => appendPathComponent ((old refs).getD {}) arg
  let some site := namedAppendIndex? e s.view.format | throw "expected one named path"
  let p ← MappedPathSet.prepare src s 29 (keepInPlace := true)
  need (p.sites.any fun r => r.field == site.field && r.old == site.old) "named path is outside elected fields"
  let out ← storedFromPlan src arg {p with sites := p.sites.push site} ((roles.map (fun r => append r.strings)).toArray.push named)
  let (ready,_) ← pathOrNeededBytes a opts src out
  (validateBytes ready).mapError (fun err => err.message)
  let some t ← pathNameSource ready | throw "missing published ADD roles"
  need (noDefs t) "unexpected published version definitions"
  acceptMeaning src ready s t (mapStrings (fun refs => (observePathRole refs).retained ++ #[(29,some (append refs))]) s.meaning)
  let final := (← (parse ready).mapError parseErrorMessage).elf
  need ((← Run.dynStrings final .runpath) == [named] && (← Run.dynStrings final .rpath).isEmpty) "named ADD request differs"
  for tag in [DynTag.needed,.soname] do
    need ((← Run.dynStrings e tag) == (← Run.dynStrings final tag)) "changed named ADD dependency or SONAME"
  return ready

end FrozenElection
