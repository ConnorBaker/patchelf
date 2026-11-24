import RenameFile
import Init.Internal.Order.While

open Editor CommandLaw
open private CLI Word Word.text Word.bytes readMap readMapLine from Main
namespace RenameFile

private abbrev space (b : UInt8) := b == 32 || (9 ≤ b && b ≤ 13)

private theorem liftBase (act : BaseIO α) (yes : act w = .mk v t) :
    (liftM act : CLI α).run w = .ok (.ok v) t := by
  change ((fun x => Except.ok x) <$> (liftM act : IO _)) w = _
  simp [← bind_pure_comp,bindIO,baseLift,yes,pureIO]

/-- Two observations of the same open handle and the fields of their original raw rows. -/
inductive PairAt (mapfile : String) (source target : ByteArray) (w v : Void IO.RealWorld) : Prop where
  | rows
    (opened : SearchPath.openBytes mapfile.toUTF8 none w = .ok h t)
    (row : readMapLine h t = .mk bytes u) (endRow : readMapLine h u = .mk stop v)
    (first : (bytes.toList.dropWhile space).span (!space ·) = (source.data.toList,rest))
    (second : (rest.dropWhile space).takeWhile (!space ·) = target.data.toList)
    (hasSource : source.data.toList.isEmpty = false) (hasTarget : target.isEmpty = false)
    (valid : (source.data.contains 64 || target.data.contains 64) = false)
    (stopped : stop.toList.dropWhile space = []) : PairAt mapfile source target w v

theorem PairAt.parsed (p : PairAt mapfile source target w v) :
    (readMap (Word.text mapfile) {}).run w = .ok (.ok ((∅ : SymbolRename.NameMap).insert source target)) v := by
  obtain ⟨opened,row,endRow,first,second,hasSource,hasTarget,valid,stopped⟩ := p
  rename_i h t bytes u stop rest
  have ready : (SearchPath.openBytes mapfile.toUTF8).toBaseIO w = .mk (.ok h) t := by
    simp only [EIO.toBaseIO,opened]
  have pair : (∅ : SymbolRename.NameMap).containsThenInsert source target =
      (false,(∅ : SymbolRename.NameMap).insert source target) :=
    Prod.ext (Std.HashMap.containsThenInsert_fst.trans Std.HashMap.contains_empty) Std.HashMap.containsThenInsert_snd
  simp only [readMap,Word.bytes,ExceptT.run_bind,bindIO,liftBase _ ready,ExceptT.run_pure,pureIO]
  rw [show @forIn CLI Lean.Loop Unit _ _ = @Lean.Loop.forIn _ _ _ by rfl]
  rw [Lean.Loop.forIn_eq_of_monadTail]
  simp only [ExceptT.run_bind,bindIO,liftBase _ row,first,second,hasSource,hasTarget,
    Array.toArray_toList,ite_false,Bool.false_eq_true,pair,valid,ExceptT.run_pure,pureIO]
  rw [Lean.Loop.forIn_eq_of_monadTail]
  simp only [ExceptT.run_bind,bindIO,liftBase _ endRow,stopped]
  rfl

theorem fixedKey (key : ByteArray) (old : SymbolRename.Reading) :
    SymbolRename.renamed old ((∅ : SymbolRename.NameMap).insert key key) = old := by
  have same (n : ByteArray) : ((∅ : SymbolRename.NameMap).insert key key).getD n n = n := by
    simp [Std.HashMap.getD_insert]
  have identity : SymbolRename.request ((∅ : SymbolRename.NameMap).insert key key) = id := by
    funext p; rcases p with ⟨r,n⟩
    simp [SymbolRename.request,same]
  simp [SymbolRename.renamed,identity,same]

theorem selfArgsStream (mapfile file : String) (key : ByteArray) (plain : file.startsWith "-" = false)
    (p : PairAt mapfile key key w v)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) v = .ok none we)
    (read : SearchPath.readFile file we = .ok src wf)
    (admitted : Header.check src = .ok ()) (symbols : SymbolRename.read src = .ok old) :
    main ["--no-clobber-old-sections","--rename-dynamic-symbols",mapfile,file] w =
      if old.names.contains key then writeResult file src wf else .ok 0 wf := by
  rw [fixedArgs _ _ plain p.parsed quiet read admitted symbols (fixedKey key old)]
  simp [Std.HashMap.contains_insert,Array.contains]

/-- A successful changing ordinary rename with preserved old pool is published by this actual argv. -/
theorem changedStream (mapfile file : String) (source target : ByteArray) (plain : file.startsWith "-" = false)
    (p : PairAt mapfile source target w v) (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) v = .ok none we)
    (read : SearchPath.readFile file we = .ok src wf) (admitted : Header.check src = .ok ())
    {out : {b // ∃ old, SymbolRename.read src = .ok old ∧
      SymbolRename.read b = .ok (SymbolRename.renamed old ((∅ : SymbolRename.NameMap).insert source target))}}
    (plan : SymbolRename.publication src ((∅ : SymbolRename.NameMap).insert source target) none = .ok (out,matched))
    (changed : out.val ≠ src) (named : Section.namedEntry src ".dynstr".toByteArray = .ok s)
    (kept : s.file.bytes out.val = s.file.bytes src) :
    main ["--no-clobber-old-sections","--rename-dynamic-symbols",mapfile,file] w = writeResult file out.val wf :=
  changedArgs _ _ plain p.parsed quiet read admitted plan changed named kept

theorem denied (file : String) (src : ByteArray) (failed : writeOutput file src wf = .error e t) :
    writeResult file src wf =
      (do (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) t := by
  have previous : fileErrors (do writeOutput file src; return 0) wf = writeResult file src wf := writeResult_of rfl
  rw [← previous]
  simp [-bind_pure_comp,fileErrors,catchIO,bindIO,failed,pureIO]

end RenameFile
