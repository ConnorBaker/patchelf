import Recovery
open Patchelf Elf CLI ClassView MappedPathSet
namespace BareRunpath

attribute [local irreducible] pathNameSource acceptElected PathOccurrences.validatedRepair pathProgramReads
  validateBytes ordinaryPathBody IO.FS.readBinFile parse commandSectionNames
  MappedPathSet.stored spellingPlan finishChecked checkedCandidate
  PathOccurrences.evidence setClassPath separateOrdinaryPool

theorem storedAbsent (original : pathNameSource src=.ok (some s))
    (fresh : (acceptElected src s s raw false src).isOk=false)
    (suffix : ((FileTrailer.split src e).body == src)=false) : storedMode? src raw e false=none := by
  simp [storedMode?,original,fresh,suffix,guard,Except.toOption]

private theorem pureLeft (x : α) (k : α → IO β) : (pure x >>= k)=k x := rfl

theorem preferredError (mode : o.forceRpath=false) (origin : ordinaryPathInput (args raw d f) src=pure pe)
    (absent : storedMode? src raw pe.elf false=none)
    (original : pathNameSource src=.ok (some s))
    (body : ordinaryPathBody (args raw d f) o src true pe u=.ok b v)
    (check : PathOccurrences.check src s raw false b=.error reason)
    (repair : PathOccurrences.validatedRepair src s raw false b=.error repairWhy) :
    preferredPathOutput (args raw d f) o src u=.error (IO.userError reason) v := by
  simp only [preferredPathOutput,origin,pureLeft]
  have path : ((args raw d f).pathValue "--set-rpath").getD {}=raw := rfl
  have keep : (args raw d f).has "--no-clobber-old-sections"=false := rfl
  simp only [path,keep,Bool.not_false,if_true,mode,absent]
  change EST.bind _ _ u = _
  simp only [EST.bind,body,original,IO.ofExcept,pureLeft,PathOccurrences.checkOrRepair,check,repair]
  rfl

private theorem shortFails (plan : spellingPlan src s raw false=.error why) :
    shortened src s raw false=.error why := by
  simp [shortened,rewriteSpelling,plan,bind,Except.bind]

theorem classError (elected : PathOccurrences.evidence src raw false=.ok (.registered (some s)))
    (one : PathOccurrences.multiple s=false) (plain : raw.data.contains 0=false)
    (identity : checkedCandidate src s raw false src=.error stale)
    (absent : MappedPathSet.stored src s 29 raw=.error missing)
    (exhausted : spellingPlan src s raw false=.error why)
    (write : setClassPath src raw false none (page.getD 4096) false=.error denied) :
    classCandidate src raw page=.error why := by
  have zero : (0 : UInt8) ∉ raw.data := by simpa using plain
  simp [classCandidate,elected,PathOccurrences.Evidence.place,PathOccurrences.Evidence.choose,
    PathOccurrences.choose,one,zero,chooseSet,chooseChanged,identity,write,absent,
    shortFails exhausted,bind,Except.bind,Except.orElseLazy,Except.map,pure,Except.pure]
  rfl

end BareRunpath
