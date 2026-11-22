import Selection
open Patchelf Elf CLI ClassView MappedPathSet
namespace AddPublication

private abbrev marked {ε α : Type} (r : Except ε α) : Except ε {x // r=.ok x} :=
  MonadAttach.attach (m := ExceptT ε Id) r
private def demand (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

/-- Compute a stored proposal from the file alone. The two equalities expose the exact
    remaining public IO action and the selected setter's cleanup/retry/validation. -/
def original (src component : ByteArray) (file dest : String) :
    Except String ((pe : ParsedElf) × (s : PathNameSource) × (raw : ByteArray) ×
      {candidate // parse src=.ok pe ∧ pathNameSource src=.ok (some s) ∧
        (∃ run rp, Run.dynStrings pe.elf .runpath=.ok run ∧ Run.dynStrings pe.elf .rpath=.ok rp ∧
          raw=appendPathComponent ((run.getLast? <|> rp.getLast?).getD {}) component) ∧
        stored src s 29 raw = .ok candidate ∧
        storedMode? src raw pe.elf false = finishStored src s raw candidate ∧
        ∀ w w', IO.FS.readBinFile ⟨file⟩ w = .ok src w' →
          flagFile (addArgs component dest file) {outputPath:=some dest} ⟨file⟩ w =
            fromRead (addArgs component dest file) (setArgs raw dest file) {outputPath:=some dest} ⟨file⟩ src pe
              (alternate src raw s pe dest file (finishStored src s raw candidate)) w'}) := do
  let ⟨pe,hp⟩ ← marked (parse src) |>.mapError reprStr
  let e := pe.elf
  let ⟨width⟩ ← demand (src[4]?=some 2 ∧ src[5]?=some 1 ∧ e.header.objType=3)
    "requires a little-endian wide DSO"
  let ⟨(),names⟩ ← marked (commandSectionNames e)
  let ⟨run,hr⟩ ← marked (Run.dynStrings e .runpath) |>.mapError reprStr
  let ⟨rp,ha⟩ ← marked (Run.dynStrings e .rpath) |>.mapError reprStr
  let ⟨some s,hs⟩ ← marked (pathNameSource src) | throw "no original path roles"
  let old := run.getLast? <|> rp.getLast?
  let agrees := fun (r : PathNameRole) =>
    (ShrinkPath.occurrences r.strings Prod.fst Prod.snd).1 == old.map some
  let ⟨roles⟩ ← demand ((!s.linked.isEmpty && !s.worlds.isEmpty && s.linked.all agrees &&
    s.worlds.all (fun (_,rs) => !rs.isEmpty && rs.all agrees))=true) "original path roles disagree"
  let raw := appendPathComponent (old.getD {}) component
  have route := addPathSet_fromOriginal (addArgs component dest file) src e "--add-rpath" component rp run s
    rfl rfl rfl hr ha hs (old:=old) (agrees:=agrees) (read:=roles)
  have shape : addPathSet? (addArgs component dest file) src e = some (setArgs raw dest file) := route
  let ⟨rawOK⟩ ← demand ((!raw.isEmpty && !raw.data.contains 0)=true) "empty or interior-NUL request"
  let ⟨changed⟩ ← demand ((acceptElected src s s raw false src).isOk=false) "original already eligible"
  let ⟨whole⟩ ← demand (((FileTrailer.split src e).body == src)=true) "original trailer"
  let ⟨cache⟩ ← demand (((ResolutionCache.cacheOwner src e).toOption == some none &&
    (s.view.runtimeCacheNotes src).toOption.any List.isEmpty && (pathProgramReads src e).isEmpty)=true)
    "cached or protected original"
  let ⟨single⟩ ← demand (PathOccurrences.multiple s=false) "multiple original paths"
  let ⟨c,hc⟩ ← fromPool src raw s
  match hpool : requirePathPool src e with
  | .ok _ => throw "typed pool admitted"
  | .error why =>
    have selected := storedSelection src raw c e s rawOK hs changed whole cache single why hpool hc
    return ⟨pe,s,raw,c,hp,hs,⟨run,rp,hr,ha,rfl⟩,hc,selected,by
      intro w w' rd
      rw [reached _ _ _ _ _ _ _ w w' rd width.1 width.2.1 hp names width.2.2 shape,
        preferredSelection _ _ _ _ _ _ hp names width.2.2 hs,selected]⟩
end AddPublication
