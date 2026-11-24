import NixFixup
import Editor.SearchPath.FirstProvider
open Editor NixFixup

/-- A caller already knows its source rows and the exact primitive file opens.
    The stored certificate's own fields determine by which file action it uses them. -/
theorem publishKnown (c : Publication src oracle) (file : String) (reversed : Bool)
    (dep old : ByteArray) (rows : Dynamic.pathNames? src = .ok (some (Fit.ordered reversed dep old)))
    (plain : file.startsWith "-" = false) (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : IO.FS.readBinFile file env = .ok src wr)
    (actual : Opened src (probes oracle dep true (SearchPath.components old true)) wr next) :
    mainBytes (["--shrink-rpath",file].map String.toUTF8) w = (do
      try writeOutput file c.output; return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) next := by
  apply c.file file w env wr next plain quiet read
  have eq := c.names
  rw [rows] at eq
  cases h : c.reversed <;> cases reversed <;> simp [h, Fit.ordered] at eq
  all_goals obtain ⟨rfl, rfl⟩ := eq; exact actual

/-- Read the actual emitted pathname before testing the first eligible directory. -/
theorem firstOnFile (c : Publication src oracle) (hit : ByteArray → Bool)
    (stable : ∀ d ∈ FirstProvider.directories c.originalPath, d[0]? = some 47 →
      hit d = oracle (d.push 47 ++ c.dependency)) :
    (Dynamic.printPath? c.output).map (Option.map fun p => (FirstProvider.directories p).find? hit) =
      .ok (some ((FirstProvider.directories c.originalPath).find? hit)) := by
  obtain ⟨_,_,_,_,_,printed⟩ := c.retained.2.2.1
  rw [printed]
  change Except.ok (some ((FirstProvider.directories c.target.toUTF8).find? hit)) = _
  rw [c.path, FirstProvider.first_shrink c.originalPath [c.dependency] oracle c.dependency (by simp) hit stable]

#eval show IO Unit from do
  let dir := (← IO.getEnv "NIX_SHRINK_PACKAGES").get!
  for profile in ["four","six"] do
    for order in ["normal","swapped"] do
      let pkg := dir ++ "/" ++ profile ++ "-" ++ order
      let src ← IO.FS.readBinFile (pkg ++ ".input")
      let out ← IO.FS.readBinFile (pkg ++ "/engine.so")
      let target ← IO.FS.readFile (pkg ++ ".target")
      let old ← IO.FS.readFile (pkg ++ ".old")
      let opened := (← IO.FS.readFile (pkg ++ ".opens")).splitOn "\n" |>.map String.toUTF8
      let winner := opened.getLast!
      let oracle := fun (p : ByteArray) => p == winner
      let cert ← IO.ofExcept (NixFixup.fromOriginal src oracle)
      unless cert.target == target && cert.originalPath == old.toUTF8 && cert.output == out &&
          cert.dependency == "libfit.so".toUTF8 && cert.reversed == (order == "swapped") do
        throw (IO.userError "published fields mismatch")
      let expected := opened.map fun p => (p, p == winner)
      let requests := probes oracle cert.dependency true (SearchPath.components cert.originalPath true)
      unless requests == expected do throw (IO.userError "trace differs from real opens")
      let selected ← NixFixup.probe src cert.originalPath cert.dependency
      unless selected == cert.target.toUTF8 do throw (IO.userError "run differs from selected path")
      for (f,b) in requests do
        unless (← SearchPath.provider src f) == b do throw (IO.userError "primitive provider states differ")
      IO.println s!"{profile} {order}: source rows, target, {requests.length} opens, bytes and native writer agree"

#print axioms publishKnown
