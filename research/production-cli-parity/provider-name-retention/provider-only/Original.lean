import StandaloneProvider
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement ProviderSource VersionWord.Joint
def checkOriginal (args : List String) : IO Unit := do
  for k in args do
    let src ← IO.FS.readBinFile (k ++ ".src")
    let f := "libchoice.so".toUTF8
    let t := "foo.so".toUTF8
    let codes := match k with
      | "onesite" => List.replicate 5 31
      | "samepool" => List.replicate 7 31
      | "pathless" | "pathless-split" => [21,21,21,8,8,8,8]
      | _ => [31,31,31,8,8,8,8]
    match owner src with
    | .error e => IO.println (k,"owner error",e)
    | .ok o =>
      IO.println (k,"serial",((fun _ => ()) <$> declined src f t o.source o.elected 4096))
      IO.println (k,"source",((fun _ => ()) <$> evidence src none [(f,t)] o 0 0 codes))
    match StandaloneProvider.fromOriginal src f t 0 0 codes with
    | .error e => IO.println (k,"public error",e)
    | .ok good =>
      IO.println (k,"public",good.val.size)
      IO.FS.writeBinFile (k ++ ".cert") good.val

#eval checkOriginal ["base","pathless","duplicate","samepool","onesite","pathless-split"]
