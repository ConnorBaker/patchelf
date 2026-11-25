# A dependency string with two independent readers

An LLD-built AArch64 package calls `api@V1`, retains `left() + right()`, and exports a C pointer named `saved`. Its original directory `$ORIGIN/old` contains `libversions.so`. The requested edit selects `$ORIGIN/new/librevision.so`. We changed one original ELF word per control and kept the program and provider code fixed. Every original and every edited program returned 35 and 3 for the two calls. The resolved GOT slot and `dladdr` identify the actual old or new provider in every process. The table records additional package readings that distinguish the byte assignments. [Package and process driver](retained.py) · [ELF identities, fresh readings and errors](retained.json)

| Original reader | Original value | Raw in-place assignment | Fixed-spelling constructor |
| --- | --- | --- | --- |
| Separate SONAME and ordinary C pointer | `client.so`, `versions.so` | Both retained | Admits |
| SONAME at NEEDED + 3 | Already-loaded `versions.so` | Original resident name lookup fails after the change to `revision.so` | Refuses conflicting string bytes |
| SONAME at NEEDED + 11 | Already-loaded `.so` | Original resident lookup succeeds | Admits |
| Relocated C pointer at NEEDED + 3 | `versions.so` | `revision.so` | Refuses a changed retained byte |
| Relocated C pointer at NEEDED + 4 | `ersions.so` | `evision.so` | Refuses a changed retained byte |
| Relocated C pointer at NEEDED + 11 | `.so` | `.so` | Admits |

The SONAME source changes the index of DT_SONAME. Its ELF owner and the dependency both subscribe to the same suffix through the terminating NUL. We load the DSO by path and ask glibc to find the already-loaded object by the original SONAME with `RTLD_NOLOAD`. For the pointer controls the altered word is instead the addend of the sole `R_AARCH64_RELATIVE` relocation initializing `saved`. No enrolled ELF string index names that pointer. A fresh process reads the actual pointer through its exported data symbol and consumes the complete C string. At offset +4, retaining just the first byte would preserve `e` and still change the string. The selected editor already has a reader for this case that extends a relative referent inside the string table through its terminating NUL. [Existing referent interpretation](../../../../editor/Editor/Dynamic.lean#L353) · [Constructor](FixedSpelling.lean)

All six ordinary `--replace-needed … --set-rpath …` commands succeeded and preserved their original independent observations, including both uses of the unchanged suffix. On its three admissions the fixed constructor matched the raw assignment byte for byte. On its three refusals the ordinary command found a working layout. These cases distinguish a sufficient construction rule and the broader public setter domain. The comparison exercises one named object and one actual C-pointer consumer and establishes finite package behavior. [Case receipt](retained.json)

`python3 -B retained.py` builds the generated package in a private directory and strictly recompiles the fixed-spelling module against the editor’s built Lean interfaces. Use the pinned AArch64 SDK and the indicated LLD binary. On completion the temporary packages and proof artifacts are removed. [Replay](retained.py)
