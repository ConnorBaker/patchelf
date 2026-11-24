# An active program directory can reuse the old interpreter bytes

The upstream switch disables the optional Z fill of replaced file-backed sections. An independent write can still reuse that same storage. I linked the same GNU C program as a PIE and as an ordinary ET_EXEC. The program opens its own executable, reads the complete original interpreter string at a supplied file offset and prints whether it still matches, including its NUL. The original prints 1. Adding three equivalent dot components to its interpreter leaves both programs executable. All four edited files print 0 and exit 23. The active program-header table covers the entire original interpreter string in every output. An external user asking to preserve that original file observation is asking for a stronger property than the flag delivered on either source. [Pinned fill and subsequent section writes](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L712-L749) · [Original package where the flag does preserve the old interpreter](../README.md)

| Link type | Flag | Original interpreter offset | Edited interpreter offset | Copies of original terminated pathname | Pages inserted by the ET_EXEC shift |
|---|---|---:|---:|---:|---:|
| PIE | off or on | 568 | 132864 | 0 | 0 |
| ET_EXEC | off or on | 568 | 624 | 0 | 1 |

The PIE result also excludes the explanation that only the ET_EXEC page shift invalidates the original file reader. On each source, selecting the flag changed neither the observed old string nor the new one. For a positive GNU DSO control, growing RUNPATH preserves the old SONAME only when the optional fill is disabled, while both variants retire the old RUNPATH itself. A claim about file retention should identify which operation could write the particular interval after optional erasure. [DSO control and package observations](../README.md) · [ET_EXEC page movement](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L514-L542)

Run `python3 -B replay.py` on GNU AArch64 Linux. It builds the pinned C++ reference and both package executables in a temporary directory, checks the new interpreter independently from the section directory, runs each program and removes its build. The recorded system used GNU bfd 2.42. [Replay](replay.py)
