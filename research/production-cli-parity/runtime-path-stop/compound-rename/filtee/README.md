# Filter library names are retained observations

Two ordinary GNU ld shared libraries show why preserving NEEDED and SONAME alone is insufficient for a path edit. The main DSO defines a function returning 13. Its filtee, libactual.so, defines the same function returning 42. One DSO declares DT_FILTER and requires the filtee, while the other declares DT_AUXILIARY. The requested new RUNPATH retains the original first directory, $ORIGIN, where the tested provider resides. All four original objects return 42. The experiment uses native AArch64 glibc and fresh processes. No input ELF bytes are patched. [Linker commands and controls](replay.py) · [Native function call](call.py).

| Source and edit | 2f7b2b94 | Upstream master |
| --- | --- | --- |
| Filter name shares the old path's suffix | Returns 42 | Opening the DSO fails because the filtee name now consists of twelve X bytes |
| Auxiliary name shares the old path's suffix | Returns 42 | Opens and returns the fallback implementation's value 13 |
| Filter or auxiliary name stored separately | Returns 42 on both files | Returns 42 on both files |

GNU ld shares the terminating NUL between the original path and libactual.so on the two failing inputs. Changing just the obsolete directory's basename to libunused.so makes the filtee name disjoint while retaining the same lookup environment and the same requested $ORIGIN. All eight ordinary edits exit successfully. The 2f7 reader reports the requested path across its linked view and mapped roles and equality of its retained meanings on **both** editors' outputs. That observer omits FILTER and AUXILIARY, so it accepts two outputs with different execution behavior on the same host. [Original and emitted string indices, four-tag pure readbacks and actual calls](result.json) · [Lean observer probe](PathRole.lean).

The requested pathname edit and its retained name reads can share one runtime DYNAMIC/pool acquisition. The existing research classifier already includes both tags alongside CONFIG, DEPAUDIT, AUDIT and the four common tags. The normal C++ reference enumeration reads four DYNAMIC string tags plus section-symbol and version names. This review supports adding the two demonstrated observers to the common operation and testing proof coverage when the others are elected. It establishes no guarantee for arbitrary unknown tags or a different loader. [Research classifier](../../../../dynamic-path-window/insertion/placement/comparison/cstring-value-projection/sources/RoleCore.lean) · [Upstream reference enumeration](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2917).

Run replay.py with the 4.29.1 --lean compiler, --candidate 2f7b2b94 and --upstream 2b4b49d3 ordinary executables, and a fresh --work directory. Set LEAN_PATH to the compiled 2f7b2b94 project and Cli artifacts. The runner clears loader environment overrides for the measured child processes.
