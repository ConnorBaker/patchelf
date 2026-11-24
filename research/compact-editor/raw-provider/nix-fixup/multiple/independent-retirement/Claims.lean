import Audit
open Lean in
run_meta do
  for name in [``Fit.OrderedPublished,``Fit.Published,``Fit.WriteFact,``Fit.ordered,``NixFixup.Publication.mk,``NixFixup.Publication.names,``NixFixup.Publication.path,``NixFixup.Publication.retained,``NixFixup.Publication.file] do
    let info ← getConstInfo name
    let decl := if [``Fit.OrderedPublished,``Fit.Published,``Fit.WriteFact,``Fit.ordered].contains name then info.value! else info.type
    let digest ← IO.Process.run {cmd := "sha256sum"} (some (toString (repr decl)))
    IO.println s!"{name} {digest.trimAscii.toString.take 64}"
