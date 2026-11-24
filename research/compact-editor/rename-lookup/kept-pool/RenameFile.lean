import OneInput
open Editor CommandLaw
open private CLI Word Word.text Word.write NameSet Command Command.mk Command.renames options readMap fileEdit readInput textInput Word.bytes debugLine processWords runWords from Main
namespace RenameFile

def cmd (file : String) (m : SymbolRename.NameMap) (keep : Bool) (debug := false) : Command :=
  Command.mk keep #[Word.text file] (some m) none none debug false .empty false none false none false none
    false false {} false false false [] [] {} false false false none none []


theorem fileFixed (src : ByteArray) (file : String) (m : SymbolRename.NameMap) (keep : Bool)
    (h : Header.check src = .ok ()) (read : SymbolRename.read src = .ok old)
    (fixed : SymbolRename.renamed old m = old) :
    fileEdit src (cmd file m keep) = pure (if old.names.any m.contains then some src else none) := by
  have hp : ∃ o, SymbolRename.publication src m none = .ok (o,old.names.any m.contains) ∧ o.val = src := by
    unfold SymbolRename.publication
    simp only [Dynamic.witness_ok read,bind,Except.bind,fixed,↓reduceDIte,pure,Except.pure]
    exact ⟨_,rfl,rfl⟩
  obtain ⟨o,ho,os⟩ := hp
  cases keep <;> simp [fileEdit,cmd,h,ho,os,IO.ofExcept,ByteArray.isEmpty]
private def beforeFile (m : SymbolRename.NameMap) : Command :=
  Command.mk true #[] (some m) none none false false .empty false none false none false none
    false false {} false false false [] [] {} false false false none none []

private theorem parse (mapfile file : String) (plain : file.startsWith "-" = false) :
    textOptions start ["--no-clobber-old-sections","--rename-dynamic-symbols",mapfile,file] =
    (do return some (cmd file (← readMap (Word.text mapfile) {}) true)) := by
  have consume (m) : options (beforeFile m) [Word.text file] = pure (some (cmd file m true)) := by
    rw [plainInput _ file plain]; rfl
  change (do let m ← readMap (Word.text mapfile) {}; options (beforeFile m) [Word.text file]) = _
  simp only [consume]

private def action (file : String) (m : SymbolRename.NameMap) : IO UInt32 := do
  let (d,b) ← readFileMode file
  if let some data ← fileEdit b (cmd file m true d) then
    if d then debugLine (s!"writing {file}").toUTF8
    writeOutput file data
  return 0

private theorem process (mapfile file : String) (plain : file.startsWith "-" = false) :
    processWords (["--no-clobber-old-sections","--rename-dynamic-symbols",mapfile,file].map Word.text) =
    (do let m ← readMap (Word.text mapfile) {}; liftM (action file m)) := by
  have opts := parse mapfile file plain
  simp only [start,fileCommand,textOptions,Option.toArray,Option.map_none,List.map_cons,List.map_nil] at opts
  simp [processWords,opts,action,readFileMode,Word.write,Word.bytes,cmd,
    ← Array.forIn_toList,List.forIn_cons,bind_assoc,readInput]
  congr 1
  funext m
  iterate 3 congr 1
  funext level
  cases level <;> simp [← bind_pure_comp]
  all_goals repeat' (congr 1; funext x)
  all_goals rename_i out
  all_goals cases out <;> simp <;> rfl
theorem fileAt (mapfile file : String) (plain : file.startsWith "-" = false)
    (mapRead : (readMap (Word.text mapfile) {}).run w = .ok (.ok m) wm) :
    main ["--no-clobber-old-sections","--rename-dynamic-symbols",mapfile,file] w =
    fileErrors (action file m) wm := by
  change runWords _ w = _
  simp only [runWords,process _ _ plain,fileErrors,bindIO,catchIO,baseLift,EIO.toBaseIO,
    ExceptT.run_bind,mapRead,ExceptT.run_liftM,← bind_pure_comp]
  cases action file m wm <;> simp only [bindIO,baseLift] <;> rfl

theorem fixedArgs (mapfile file : String) (plain : file.startsWith "-" = false)
    (mapRead : (readMap (Word.text mapfile) {}).run w = .ok (.ok m) wm)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) wm = .ok none we)
    (load : IO.FS.readBinFile file we = .ok src wf)
    (head : Header.check src = .ok ()) (source : SymbolRename.read src = .ok old)
    (fixed : SymbolRename.renamed old m = old) :
    main ["--no-clobber-old-sections","--rename-dynamic-symbols",mapfile,file] w =
      if old.names.any m.contains then writeResult file src wf else .ok 0 wf := by
  rw [fileAt _ _ plain mapRead]
  have opened := readFileMode_quiet quiet load
  have effect := fileFixed src file m true head source fixed
  cases hit : old.names.any m.contains
  · simp [-bind_pure_comp,fileErrors,action,catchIO,bindIO,opened,effect,hit,pureIO]
  · simp only [ite_true]
    apply writeResult_of
    simp [-bind_pure_comp,action,bindIO,opened,effect,hit,pureIO]

/-- Transport a changing ordinary rename through flagged file publication. -/
theorem changedArgs (mapfile file : String) (plain : file.startsWith "-" = false)
    (mapRead : (readMap (Word.text mapfile) {}).run w = .ok (.ok m) wm)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) wm = .ok none we)
    (load : IO.FS.readBinFile file we = .ok src wf)
    (admitted : Header.check src = .ok ())
    (plan : SymbolRename.publication src m none = .ok (out,matched))
    (changed : out.val ≠ src) (named : Section.namedEntry src ".dynstr".toByteArray = .ok s)
    (kept : s.file.bytes out.val = s.file.bytes src) :
    main ["--no-clobber-old-sections","--rename-dynamic-symbols",mapfile,file] w =
      writeResult file out.val wf := by
  rw [fileAt _ _ plain mapRead]
  apply writeResult_of
  have opened := readFileMode_quiet quiet load
  have edit : fileEdit src (cmd file m true) = pure (some out.val) := by
    simp [fileEdit,cmd,admitted,plan,changed,named,kept,IO.ofExcept,ByteArray.isEmpty]
  simp [-bind_pure_comp,action,bindIO,opened,edit,pureIO]
end RenameFile
