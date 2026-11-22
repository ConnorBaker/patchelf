import RowPair
open Patchelf Elf ClassView StoredNeeded MappedPathSet
namespace StoredDispatch

private def join (r : PathRoleValue (Option ByteArray)) := r.retained ++ r.paths

theorem requested (s t : PathNameSource) (raw : ByteArray)
    (symbols : t.meaning.symbols=s.meaning.symbols)
    (linked : t.linked.map (fun r => observePathRole r.strings) =
      s.linked.map (fun r => StoredSections.requested raw r.strings))
    (worlds : t.worlds.map (fun (p,rs) => (p,rs.map fun (r : PathNameRole) => observePathRole r.strings)) =
      s.worlds.map (fun (p,rs) => (p,rs.map fun (r : PathNameRole) => StoredSections.requested raw r.strings))) :
    normalize t.meaning=setMeaning s.meaning raw false := by
  have ls := congrArg (Array.map join) linked
  have ws := congrArg (List.map fun (p,rs) => (p,rs.map join)) worlds
  unfold normalize setMeaning requestMeaning mapStrings
  congr 1
  · simpa [PathNameSource.meaning,Array.map_map,Function.comp_def,join,StoredSections.requested] using ls
  · simpa [PathNameSource.meaning,List.map_map,Function.comp_def,join,StoredSections.requested] using ws
end StoredDispatch
