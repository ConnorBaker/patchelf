# An exported object can occupy the debugger entry

The ordinary `--add-debug-tag` command at 9ab1690c and its source certifier accept an ELF in which inserting the tag changes an exported object's value. The certifier proves the interpreted DYNAMIC rows have the requested shape. A second package reading a symbol in the same bytes observes a change. [Results, source digests and all twelve layouts](results.json.gz).

| Consumer of exported oldcell | Location of its four bytes | Source | Emitted by 9ab |
|---|---|---:|---:|
| Executable uses R_386_COPY to read from DSO | Existing .data | 51 | 51 |
| Same consumer | New DT_DEBUG tag | 42 | 63 |
| Same consumer | New DT_DEBUG value | 42 | 42 |
| DSO uses R_386_GLOB_DAT to read from main | Existing .data | 42 | 42 |
| Same consumer | New DT_DEBUG tag | 42 | 43 |
| Same consumer | New DT_DEBUG value | 42 | 43 |
| Same consumer | Next terminating tag | 42 | 42 |

The table shows process exit statuses under i386 glibc. In the first program, the executable adds 42 to the actual word. The append changes one on-disk byte at offset 8144 from zero to 21. In the second program, the DSO loads the word through its resolved GOT entry and the main returns 42 for zero and 43 otherwise. Its on-disk DEBUG value stays zero. The loader installs a debugger pointer in the main program before this read. Retaining the file value alone therefore cannot establish this observation. With the symbol tables' section kinds changed to PROGBITS, the same guest results persist. The dynamic roots, hash tables and symbol entries themselves remain intact. Only the runtime lookup identifies these objects as exports. The preceding 9796 editor refused all twelve foreign requests. The upstream C editor also changed some guest results here. [Minimal i386 programs and generator](replay.py).

All fifteen previously recorded source-certifier fixtures were independently run through the normal command. Ten emitted exactly the certified bytes, and the other five preserved an existing destination. Running the pinned source certifier on eight of the new fixtures, including the two live-value counterexamples, yielded the same bytes as the native command. The unchanged upstream `add-debug-tag.sh` and `invalid-elf.sh` pass on their original host fixtures. Giving the unchanged add-debug script the i386 tag-alias provider also passes its readelf check while the actual package consumer changes from 42 to 63. This is a targeted branch comparison. [Source witness replay](Inspect.lean), [original case outcomes](results.json.gz).

On the ordinary i386 DSO, repeated debug requests, a valid page size, and debug/no-sort/no-clobber modifiers select the new route. Invalid page-size arguments still fail before touching the destination. Adding a print, dependency edit or even an allowed-prefix modifier falls back to the prior rejection for this class. Upstream accepts those combinations. The source predicate certifies a single command and a bounded set of observations. Joining this implementation requires accounting for the selected exported bytes at publication and for the loader's subsequent write, or an explicit supported-source restriction that rules out the conflicts. [Eleven argv comparisons](results.json.gz).

Run `python3 replay.py --assembler AS --linker LD --qemu QEMU_I386 --sysroot I386_GLIBC --candidate LEAN --prior PREVIOUS --upstream CPP --work FRESH`. Supply i386 binutils and any host shared library paths required by the tools. The runner links both roles from assembly, changes the selected symbol's numerical section and address in both symbol tables, runs each source and emitted file, and hashes the tools and loader. For the eight certifier readbacks name the fresh working directory `portable` and run `Inspect.lean` beside it with the pinned proof imports. No network access is required.
