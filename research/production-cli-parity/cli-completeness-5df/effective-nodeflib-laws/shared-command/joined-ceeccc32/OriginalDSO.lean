import StandaloneProvider
open Patchelf Elf ClassView CLI NeededReplacement
namespace HistoricalProvider
/-- A source actually opened as ET_DYN never selects the executable's compiled DYNAMIC cursor. -/
theorem noCursor {src : ByteArray} {v : View} (seen : view src = .ok v) (dso : v.objType = 3) :
    OrderedAdd.dependencyCursor src = none := by
  unfold OrderedAdd.dependencyCursor
  rw [seen]
  change ((guard ((v.objType == 2 && v.linuxI386 src) = true) : Option Unit) >>= _) = none
  rw [dso]
  rfl
theorem bareReached {src out : ByteArray} {v : View} (seen : view src = .ok v) (dso : v.objType = 3)
    (opts : Options) (file : System.FilePath) {w w' : Void IO.RealWorld}
    (old name : ByteArray) (original : IO.FS.readBinFile file w = .ok src w')
    (elf32 : src[4]? = some 1) (chosen : checkedProvider src [(old,name)] 4096 = .ok out) :
    flagFile (ProviderSource.bare old name) opts file w =
      publishPathOrNeeded (ProviderSource.bare old name) opts file src out none
        (replacementAlternative (ProviderSource.bare old name) src) false w' :=
  ProviderSource.bareReached opts file old name original elf32 (noCursor seen dso) chosen
end HistoricalProvider
#print axioms HistoricalProvider.noCursor
