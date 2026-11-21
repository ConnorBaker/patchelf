import CombinedPublication
open Patchelf Elf CLI ClassView
def main (files : List String) : IO Unit := do
  for file in files do
    let src ← IO.FS.readBinFile file
    let label := (System.FilePath.mk file).fileName.getD ""
    let q : Span := if label == "ordinary.2" then ⟨134227088,2628⟩
      else if label == "add-needed-anchor-stripped.2" then ⟨134227376,1796⟩ else ⟨134227376,2448⟩
    let target := file ++ ".actual"
    match BalancedSource.fromSource src "libfoo.so".toUTF8 q with
    | .error why =>
      unless ["blocked","marked-cache"].contains label do throw (IO.userError why)
      IO.println s!"{label} refused: {why}"
    | .ok w =>
      unless !(["blocked","marked-cache"].contains label) do throw (IO.userError "unexpected source admission")
      let rc ← runFlags ["--remove-needed","libfoo.so","--add-needed","libfoo.so","--output",target,file]
      unless rc == 0 && (← IO.FS.readBinFile target) == w.val do throw (IO.userError "publication mismatch")
      IO.println s!"{label} matched {w.val.size} bytes"
    match BalancedSource.fromSource src "libfoo.so".toUTF8 {q with pos:=q.pos+8} with
    | .ok _ => throw (IO.userError "accepted changed external address")
    | .error _ => pure ()
