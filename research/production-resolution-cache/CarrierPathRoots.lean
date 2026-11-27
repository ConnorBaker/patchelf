import CarrierSource
import DedicatedPathRoots

namespace SharedRealization.Source
open Editor Editor.Header ElfTheory DedicatedSource
open private has from DedicatedResources

def pathRoots? (o : Source src observe origin) (room : (o.plan extra policy external).room src) :=
  let program := DedicatedPathRoots.Program.substitute room o.t o.assignment.2 o.projected
    o.assignment_size o.decoded o.inactive (.head _)
  DedicatedPathRoots.fromRows? o.old (o.plan extra policy external) room o.s o.t o.labels o.ls program

theorem pathRoots?_some (o : Source src observe origin) (room : (o.plan extra policy external).room src)
    (found : Section.Scope.lookup? (o.s.rows,o.labels.file.bytes src) ".dynstr".toUTF8 = .ok (some strings))
    (chosen : o.s.rows[o.old.root.named.info]? = some link)
    (facts : DedicatedPathRoots.Facts o.old o.s o.t o.labels strings link)
    (bounds : ∀ a ∈ PathTransport.payloads o.old, a.stop ≤ src.size)
    (kept : preserves src (PathTransport.payloads o.old) (o.writes policy)) : (o.pathRoots? room).isSome := by
  unfold pathRoots?
  apply DedicatedPathRoots.fromRows?_some room o.ls _ _ _ _ found chosen facts bounds kept
  · simp [OriginalTable.scheduled,plan,writes]
  · simp [has,plan]
  · simp [has,plan]

end SharedRealization.Source
