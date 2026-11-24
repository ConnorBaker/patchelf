import MapStream
open Editor
open private readMapLine from Main
namespace RenameFile

/-- The original versioned DSO case and the changing map from the Nix zlib package. -/
private def exampleNames : Bool → String × String
  | false => ("vapi","vapi")
  | true => ("compress2","private_package_compress2")

theorem literalRows (zlib : Bool) (mapfile : String)
    (opened : SearchPath.openBytes mapfile.toUTF8 none w = .ok h t)
    (row : readMapLine h t = .mk ((exampleNames zlib).1 ++ " " ++ (exampleNames zlib).2 ++ "\n").toUTF8 u)
    (endRow : readMapLine h u = .mk stop v) (stopped : stop = "\n".toUTF8 ∨ stop = .empty) :
    PairAt mapfile (exampleNames zlib).1.toUTF8 (exampleNames zlib).2.toUTF8 w v := by
  apply PairAt.rows (rest := (" " ++ (exampleNames zlib).2 ++ "\n").toUTF8.data.toList) opened row endRow
  case stopped => rcases stopped with rfl | rfl <;> cbv
  all_goals cases zlib <;> cbv
end RenameFile
