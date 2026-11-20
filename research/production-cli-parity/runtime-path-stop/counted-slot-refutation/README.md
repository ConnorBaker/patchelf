# What a counted path operand observes

An ordinary `--set-rpath @operand` on the GNU-linked fixture stores the eight bytes of `/p\0other` and a final NUL at the selected RUNPATH string index. The file already contains an independent copy in .rodata. Change just the first byte after the embedded NUL at the selected index. Both files still print `/p`, both pass the actual ba409658 `PathOccurrences.check` against the same original request, and both contain the entire requested spelling somewhere. Only the first contains it at the index selected by the linked DYNAMIC entry. This second file is an adversarial checker input produced by the experiment. The ordinary setter produced the correct first file. [Exact observations](observations.json) · [Actual checker invocation](Check.lean).

The stronger observation can be expressed without choosing a string-pool layout. Reopen the linked DYNAMIC declaration in the result, follow its own section link, select the requested path row, and compare the declared bounded bytes at its index with the entire operand followed by NUL. For a loader client separately reopen its mapped DYNAMIC and compare the tag and string through its first NUL. A client that reads a counted memory span beyond that terminator elects an additional observation. The ordinary ELF string-table interpretation gives the referenced string through the terminator. [ELF string tables](https://gabi.xinuos.com/elf/04-strtab.html).

Use an AArch64 GNU assembler/linker and set LEAN_PATH to the ba409658 product and Cli build library directories. The output argument must be a fresh directory. [Fixture](probe.s) · [Reproducer](replay.py).

```sh
python3 replay.py --editor /absolute/path/to/ba409658 --lean /absolute/path/to/lean-4.29.1/bin/lean --out /tmp/new-counted-check
```
