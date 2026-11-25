import CallbackPublic
import Lean

open Lean in
run_meta do
  for name in [``CallbackPublic.qualify, ``CallbackPublic.readFailure, ``CallbackPublic.refusal,
      ``CallbackPublic.Publication.fileLaw, ``CallbackPublic.Publication.mk, ``CallbackSource.Offer.mk] do
    let info ← getConstInfo name
    let digest ← IO.Process.run {cmd := "sha256sum"} (some (repr info.type).pretty)
    IO.println s!"{name} {(digest.take 64).toString}"
