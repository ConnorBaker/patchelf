module
public import Patchelf.CLI.Flags
@[expose] public section
open Patchelf Elf ClassView StoredNeeded MappedPathSet CLI
namespace FieldAssignments

def split (src : ByteArray) (ws : Words) (reads : List Span) : Words × List Span :=
  let (same,changed) := ws.partition (fun (s,b) => s.bytes src == b)
  (changed.eraseDups,(same.map Prod.fst ++ reads).eraseDups)

def realize (src : ByteArray) (ws : Words) (reads : List Span) : Except String ByteArray := do
  let (edits,keep) := split src ws reads
  need (decide (Licensed src edits keep)) "incompatible shared path-index bytes"
  return emit src edits

def fromPlan (src text : ByteArray) (p : Plan) (goals : Array ByteArray) : Except String ByteArray := do
  need (goals.isEmpty || goals.size == p.sites.size) "missing path request for elected role"
  let some _ := p.sites[0]? | throw "missing path index"
  let some picked ← PathIndex.prepare p.sites text (fun _ => true) goals p.sites.toList
    | throw "requested path absent from an elected pool"
  let out ← realize src (PathIndex.words p.format picked ++ p.fixed) p.reads
  retainRuntimeRelocations src out
  return out
end FieldAssignments

namespace FieldAssignments
def ordinary (a : FlagArgs) (opts : Options) (src : ByteArray) (e : ElfFile)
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
  let p ← prepare src s 29
  need (p.sites.any fun r => r.field == site.field && r.old == site.old) "named path is outside elected fields"
  let out ← fromPlan src arg {p with sites := p.sites.push site} ((roles.map (fun r => append r.strings)).toArray.push named)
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

end FieldAssignments
