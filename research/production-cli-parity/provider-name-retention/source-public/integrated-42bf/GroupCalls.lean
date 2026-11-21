import ShippingPublic
open Patchelf CLI
def groupCalls (input dest : System.FilePath) : IO Unit := do
  for (file,changed) in [("coherent-29",true),("partial-29",true),("split-index",false),("split-stored",false)] do
    let text := (if changed then "$ORIGIN/b" else "$ORIGIN/a").toUTF8
    let name := (if changed then "VER_2" else "foo.so").toUTF8
    flagFile (Mixed.args text "libchoice.so".toUTF8 name false) { outputPath := some (dest / file) } (input / file)
#eval show IO Unit from do groupCalls ((← IO.getEnv "PROVIDER_CASES").getD "cases") ((← IO.getEnv "PROVIDER_OUTPUTS").getD "out")
