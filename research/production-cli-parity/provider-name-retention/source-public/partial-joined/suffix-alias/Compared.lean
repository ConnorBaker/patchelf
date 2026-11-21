import SuffixPublication
import ChangedProvider
open ProviderSource
#eval show IO Unit from do
  for file in ["coherent-28","coherent-29","partial-29","coherent-30","coherent-31","aux-29"] do
    let b ← IO.FS.readBinFile file
    let old := "libchoice.so".toUTF8
    let name := "VER_2".toUTF8
    let codes := List.replicate 7 31
    let full := (changedSource b "$ORIGIN/b".toUTF8 old name 1 1 codes).map Subtype.val
    let suffix := (suffixSource b "$ORIGIN/b".toUTF8 old name 1 1 codes).map Subtype.val
    IO.println (file,full.map ByteArray.size,suffix.map ByteArray.size,full.toOption == suffix.toOption)
