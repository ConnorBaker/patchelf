# Independent section and mapped DYNAMIC paths

Four loadable AArch64 shared libraries vary the section RUNPATH and the path glibc reads. A later one-byte PT_LOAD at 0x1fff0 maps a copy of the whole 4 KiB page containing DYNAMIC. The LOAD starts are sorted. The checked-in app reads the loaded link map after dlopen and decodes active RPATH and RUNPATH occurrences using its string pool.

Compile the base library using the leading-symbol-alias package's fixture recipe, then run the following on AArch64 with 4 KiB pages.

```sh
mkdir sources
python3 make.py base.so sources
cc -Wall -Wextra -Werror path.c -ldl -o path
python3 replay.py --editor /absolute/path/to/patchelf --sources sources --out fresh --client "$PWD/path"
```

The p0m1 source has a path only in the loaded table. Both editors print an empty line and return success on removal, and the loaded table still contains that path. When both declarations contain it (p1m1), both editors print it and the loaded output again retains it. The opposite pair p1m0 prints the physical path and loads an output with no path. These are four distinct source files. Every recorded original and output library loaded successfully. Results cover production 878d0002 and the pinned upstream C++ harness.

A second native client compiled from the same C source reopened each output of sixteen ordinary commands. Every edit succeeded. For `--set-rpath /new`, the 878d CLI prints /new on all four files, but the loaded path becomes /new only on p1m1. Upstream C++ reaches /new on three files; on p1m0 the loaded path stays absent. On the same four inputs a separately invoked pure Lean constructor wrote the surviving rows at their elected file origins. All four constructed outputs reopened with no mapped path and matched the four original experiment outputs byte for byte. Integration into ordinary dispatch and a source-useful retained-name theorem are outstanding. [Independent command and native results](root-commands.json).
