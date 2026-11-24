import Origin

#eval show IO Unit from do
  let some dir ← IO.getEnv "PACKAGE_ORIGIN" | throw (IO.userError "missing package directory")
  let b ← IO.FS.readBinFile (System.FilePath.mk dir / "emitted.so")
  let rs ← IO.ofExcept (Editor.Dynamic.read b)
  let some paths ← IO.ofExcept (Editor.Dynamic.pathNames? b) | throw (IO.userError "missing path rows")
  let rel ← IO.ofExcept (Fit.Origin.relative rs)
  let candidate := dir.toUTF8.push 47 ++ rel
  let known ← IO.FS.readBinFile (System.FilePath.mk dir / "new/libfit.so")
  let present ← try pure ((← IO.FS.readBinFile (String.fromUTF8! candidate)) == known)
    catch
      | .noFileOrDirectory .. => pure false
      | e => throw e
  let read := Fit.Origin.select dir.toUTF8 (fun p => p == candidate && present)
  unless (← IO.ofExcept (read rs)) == (← IO.ofExcept (read paths)) do throw (IO.userError "reader disagreement")
  IO.println s!"{String.fromUTF8! rel} {present}"

example : (Fit.Origin.relative [(1,"libfit.so".toUTF8),(29,"${ORIGIN}/void".toUTF8)]).isOk = false := by decide +kernel
