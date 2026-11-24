# What the ordinary version reader reads

The shared GNU hierarchy returns thirty name-field occurrences at fourteen distinct offsets. The ordinary query asks for 100 physical intervals, of which 68 are distinct. This holds before and after the RUNPATH edit on the unpadded 312-byte section. The replay checks each returned offset and string index and every physical interval in order against an independent walk of the original or emitted section. Ubuntu's installed libc, libm, libstdc++, libgcc_s and zlib had zero duplicate reads in their version-definition sections. These are query counts. Wall time and operating-system I/O were unmeasured. [Inputs and results](observed.json) · [Actual query](Trace.lean) · [Independent checks](replay.py)

Each definition supplies the successor, revision, auxiliary count and first auxiliary offset. Each auxiliary occurrence contributes a successor read during traversal and a name-word read during projection. The verified scalar-memoization alternative removes sixteen name-word reads on the shared hierarchy. The sixteen repeated successor reads remain. [Library comparison](../occurrence-review/README.md) · [Former-success trace law](../occurrence-inclusion/README.md)

Build the editor on the measured AArch64 system, put its pinned Lean SDK on PATH and run from the repository root. The fixture also uses the prior visit-limited reader at `editor/.lake/build/bin/patchelf-versioned`. [Historical builder](../build-version-reader)

```sh
python3 -B research/compact-editor/active-table-source/lld-first/occurrence-trace/replay.py editor
```
