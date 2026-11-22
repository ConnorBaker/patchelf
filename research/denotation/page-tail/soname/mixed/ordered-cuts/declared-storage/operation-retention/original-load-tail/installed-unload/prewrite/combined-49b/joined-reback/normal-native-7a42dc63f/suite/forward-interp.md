# Two ELF interpreters with identical headers

The test builds two AArch64 shared objects. Both have a nonzero entry, SONAME `ld-linux-aarch64.so.1`, a GNU version definition named `GLIBC_PRIVATE`, and no path or interpreter of their own. The kernel uses each as a real PT_INTERP for a guest. The interpreter forwards control to the guest entry from the kernel’s AT_ENTRY auxiliary value. glibc can also independently open the same file as a DSO. The files have the same length and differ in one byte at file offset 512, the immediate operand of a single instruction. The entry reads its own program headers and dynamic table. That operand controls whether the presence of DT_RPATH or DT_RUNPATH prevents it from forwarding the guest. [Source](forward-interp.S) · [Independent construction and comparison](forward-interp.py).

| Observation | Tolerates path tags | Rejects path tags |
|---|---:|---:|
| Kernel launches the original guest | 43 | 43 |
| DSO function returns after SET or FORCE | 47 | 47 |
| Kernel launches the guest after SET or FORCE | 43 | 127 |

Selected 92d, e3ba, the combined candidate and pinned upstream produced the requested tag on each input. The resulting files give the same observations in this table for every editor. The installed Nix glibc loader has its own concrete bootstrap assertion, independently exercised with the real Bash guest. The generated pair demonstrates that even the actual interpreter role, a matching version and SONAME, and successful original execution do not determine whether adding a path is compatible. A package specification that promises guest execution needs a premise about the original interpreter’s policy and the table it reads. Compatible placement of strings alone cannot establish that premise. [All 18 files and process results](forward-interp.json) · [Actual Nix interpreter and native suites](README.md).

Root also tested the already stored spelling `GLIBC_PRIVATE` on the installed Nix glibc loader. Selected 92d, e3ba and 7a42 each publish it as either RPATH or RUNPATH. Real Bash runs before each edit, then exits 127 at the assertion for the corresponding tag. Successful readback through upstream agrees on the requested text in all six files. Protecting only a new placement would leave this older route open. [Stored-spelling and kernel replay](replay-loader.py).
