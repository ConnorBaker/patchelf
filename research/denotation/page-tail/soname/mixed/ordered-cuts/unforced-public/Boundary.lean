import Earlier
open Patchelf Elf CLI ClassView MappedPathSet
namespace BareRunpath

/-- The earlier complete image and the ordinary split-body write have separate inputs. -/
theorem originalRoute (src raw : ByteArray) (dest file : String) (o : Options) (pe : ParsedElf)
    (w u v z : Void IO.RealWorld) (read : IO.FS.readBinFile ⟨file⟩ w=.ok src u)
    (cls : src[4]?=some 2) (le : src[5]?=some 1) (mode : o.forceRpath=false)
    (parsed : parse src=.ok pe) (names : commandSectionNames pe.elf=.ok ()) (kind : pe.elf.header.objType=3)
    (movable : movablePath? (args raw dest file) o src=some raw)
    (original : pathNameSource src=.ok (some s)) (fresh : (acceptElected src s s raw false src).isOk=false)
    (trailer : ((FileTrailer.split src pe.elf).body==src)=false)
    (preferred : ordinaryPathBody (args raw dest file) o src true pe u=.ok before v)
    (check : PathOccurrences.check src s raw false before=.error bad)
    (repair : PathOccurrences.validatedRepair src s raw false before=.error version)
    (elected : PathOccurrences.evidence src raw false=.ok (.registered (some s)))
    (single : PathOccurrences.multiple s=false) (plain : raw.data.contains 0=false)
    (identity : checkedCandidate src s raw false src=.error stale)
    (absent : MappedPathSet.stored src s 29 raw=.error missing)
    (exhausted : spellingPlan src s raw false=.error why)
    (write : setClassPath src raw false none (o.pageSize.getD 4096) false=.error denied)
    (ordinary : ordinaryPathBody (args raw dest file) o src false pe v=.error ordinaryWhy z) :
    flagFile (args raw dest file) o ⟨file⟩ w =
      recover (args raw dest file) o ⟨file⟩ src ordinaryWhy
        ((separateOrdinaryPool o src pe.elf raw false).toOption.map (prepare (args raw dest file) o src pe.elf)) z := by
  have acq : ordinaryPathInput (args raw dest file) src=pure pe := by
    have left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k)=k x := rfl
    simp [ordinaryPathInput,parsed,Except.mapError,names,kind,IO.ofExcept,left]
  exact afterEarlier src raw dest file o pe w u v z read cls le mode parsed names kind movable
    (preferredError mode acq (storedAbsent original fresh trailer) original preferred check repair)
    (classError elected single plain identity absent exhausted write) ordinary

end BareRunpath
