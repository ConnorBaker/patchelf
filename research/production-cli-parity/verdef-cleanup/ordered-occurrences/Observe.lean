import QualifiedCleanup
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Research.VerdefPath

def main (paths : List String) : IO Unit := do
  for path in paths do
    let src ← IO.FS.readBinFile path
    let election := readVersionDefinitions src
    let proof := certifiedCleanup? src "/new".toUTF8 false 65536
    IO.println ("file\t" ++ path)
    match election with
    | .ok table =>
      IO.println s!"table\t{table.index}\t{table.rows.data.toList}"
      for (i, name) in table.names do IO.println s!"name\t{i}\t{name.data.toList}"
    | .error e => IO.println ("reader-error\t" ++ e)
    match proof with
    | .ok _ => IO.println "qualified\tyes"
    | .error e => IO.println ("declined\t" ++ e)
