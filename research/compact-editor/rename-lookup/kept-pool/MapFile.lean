import RenameFile
open Editor CommandLaw
open private CLI Word Word.text Word.read readMap from Main

namespace RenameFile
def selfMap : SymbolRename.NameMap :=
  (∅ : SymbolRename.NameMap).insert "vapi".toUTF8 "vapi".toUTF8

set_option maxRecDepth 4096 in
theorem readSelf (mapfile : String)
    (source : IO.FS.readBinFile mapfile w = .ok "vapi vapi\n".toUTF8 wm) :
    (readMap (Word.text mapfile) {}).run w = .ok (.ok selfMap) wm := by
  have obtained : (liftM (IO.FS.readBinFile mapfile).toBaseIO : CLI _).run w =
      .ok (.ok (.ok "vapi vapi\n".toUTF8)) wm := by
    change ((fun x => Except.ok x) <$> (liftM (IO.FS.readBinFile mapfile).toBaseIO : IO _)) w = _
    simp [← bind_pure_comp,bindIO,baseLift,EIO.toBaseIO,source,pureIO]
  simp only [readMap,Word.read,ExceptT.run_bind,bindIO,obtained,ExceptT.run_pure,pureIO]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have is : List.range' 0 (Std.Legacy.Range.size [: "vapi vapi\n".toUTF8.size+1]) 1 = [0,1,2,3,4,5,6,7,8,9,10] := by rfl
  have term (i : Nat) : (decide (i < "vapi vapi\n".toUTF8.size) && "vapi vapi\n".toUTF8[i]! != 10) = decide (i < 9) := by
    by_cases h : i < 10
    · exact (show ∀ n : Fin 10, (decide (n.val < "vapi vapi\n".toUTF8.size) && "vapi vapi\n".toUTF8[n.val]! != 10) = decide (n.val < 9) by decide) ⟨i,h⟩
    · have zero : "vapi vapi\n".toUTF8.size = 10 := rfl
      rw [zero,decide_eq_false h,decide_eq_false (show ¬ i < 9 by omega)]; rfl
  simp (config := {decide := true}) only [is,term,List.forIn_cons,List.forIn_nil,
    ite_true,ite_false,pure_bind]
  let space (b : UInt8) := b == 32 || (9 ≤ b && b ≤ 13)
  let word : List UInt8 := [118,97,112,105]
  have fields : ((("vapi vapi\n".toUTF8.extract 0 9).toList.dropWhile space).span (!space ·)) = (word,32 :: word) := by
    have cut : "vapi vapi\n".toUTF8.extract 0 9 = "vapi vapi".toUTF8 := by
      apply ByteArray.ext; rw [ByteArray.data_extract]; rfl
    rw [cut]
    simp (config := {decide := true}) [ByteArray.toList,ByteArray.toList.loop,space,word,List.span] <;> rfl
  have val : ((32 :: word).dropWhile space).takeWhile (!space ·) = word := by rfl
  have pair (m : SymbolRename.NameMap) (k v : ByteArray) :
      m.containsThenInsert k v = (m.contains k,m.insert k v) :=
    Prod.ext Std.HashMap.containsThenInsert_fst Std.HashMap.containsThenInsert_snd
  dsimp only [space] at fields val
  simp only [fields,val,pair,Std.HashMap.contains_empty]
  have ending : "vapi vapi\n".toUTF8.extract (9+1) 10 = .empty :=
    ByteArray.extract_eq_empty_iff.mpr (by omega)
  have atSign : (#[118,97,112,105] : Array UInt8).contains 64 = false := by simp
  simp (config := {decide := true}) only [word,atSign,pure_bind,ite_false,ending]
  have emptyList : ByteArray.empty.toList = [] := by simp [ByteArray.toList,ByteArray.toList.loop]
  simp [emptyList, selfMap] <;> rfl

theorem fixedSelf (old : SymbolRename.Reading) : SymbolRename.renamed old selfMap = old := by
  have same (n : ByteArray) : selfMap.getD n n = n := by
    simp [selfMap,Std.HashMap.getD_insert]
  have identity : SymbolRename.request selfMap = id := by
    funext p; rcases p with ⟨r,n⟩
    simp [SymbolRename.request,same]
  simp [SymbolRename.renamed,identity,same]

theorem selfArgs (mapfile file : String) (plain : file.startsWith "-" = false)
    (bytes : IO.FS.readBinFile mapfile w = .ok "vapi vapi\n".toUTF8 wm)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) wm = .ok none we)
    (load : SearchPath.readFile file we = .ok src wf)
    (head : Header.check src = .ok ()) (source : SymbolRename.read src = .ok old) :
    main ["--no-clobber-old-sections","--rename-dynamic-symbols",mapfile,file] w =
      if old.names.contains "vapi".toUTF8 then writeResult file src wf else .ok 0 wf := by
  rw [fixedArgs _ _ plain (readSelf _ bytes) quiet load head source (fixedSelf old)]
  simp [selfMap,Std.HashMap.contains_insert,Array.contains, BEq.comm]
end RenameFile
