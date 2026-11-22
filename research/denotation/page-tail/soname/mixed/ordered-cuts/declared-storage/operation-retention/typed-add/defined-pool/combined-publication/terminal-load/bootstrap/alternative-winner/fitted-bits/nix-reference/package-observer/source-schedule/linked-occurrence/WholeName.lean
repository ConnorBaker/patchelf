import EnrolledName
import OccurrenceAt
open Patchelf Elf ClassView
namespace SourceWindow.LinkedName

/-- Whole-table product success at the enrolled ordinal also forces the key at some
    physical offset. This implication makes no assumptions about original coordinates. -/
theorem table_forces_hash {file key name : ByteArray} {t k : Nat} {v : View} {tab strings : ClassView.Section} {ns : Array (Option ByteArray)} (parsed : view file = .ok v)
    (table : v.sections[t]? = some tab) (kind : tab.kind=11) (link : v.sections[tab.link]? = some strings)
    (fit : tab.file.pos+tab.file.len ≤ file.size) (inside : k < tab.file.len/v.format.symbol.size)
    (found : StoredRunpath.names v.format (tab.file.bytes file) (strings.file.bytes file) = .ok ns)
    (selected : ns[k]? = some (some name)) (keyInName : key.data.toList <:+: name.data.toList) :
    FileByte.contains file.data key.data = true :=
  literal_of_read (Option.some.inj ((corresponding parsed table kind link fit inside found).symm.trans selected)) keyInName

end SourceWindow.LinkedName
#print axioms SourceWindow.LinkedName.table_forces_hash
