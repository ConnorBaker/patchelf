# Main's argument reader under multiple Lake targets

A package containing two provider directories gives the difference a process can observe. One directory ends in byte `ff` and contains a provider returning 37. Its UTF-8 replacement-character twin contains a provider returning 53. A GNU-linked executable starts from a third directory and returns 17. SET receives the raw directory directly or through a response file. We printed the freshly emitted RUNPATH, moved both edited programs with their providers, executed them, and withdrew the raw provider. [Package and exact POSIX argument calls](../replay.py) · [Cold build and process results](results.json)

| Lake invocations, in order | Executable-target flag at c653274db | Package-scoped flag |
| --- | --- | --- |
| `build Editor:shared patchelf` | e8c3, direct 53 and response 37 | 5d9f, both 37 |
| `build patchelf Editor:shared` | 5d9f, both 37 | 5d9f, both 37 |
| `build Editor:shared` then `build patchelf` | 5d9f, both 37 | 5d9f, both 37 |
| `build patchelf`, `build Editor:shared`, then `build patchelf` | 5d9f, both 37 | 5d9f, both 37 |

On the first build's e8c3 executable, direct SET silently published bytes `ef bf bd` for `ff`. Withdrawing the raw provider left that program returning 53. Its response-file sibling exited 127. On the released 5d9f executable, both moved programs called provider 37 and both exited 127 after withdrawal. No stock suite result has been attached to e8c3. [Individual command and call results](results.json)

`Main` belongs to the shared Editor library and the executable. Both request the same exported object file. On the failing joint build, `nm -u Main.c.o.export` shows an unresolved call to `lean_run_main`. On each corrected build it shows `editor_run_bytes`, the C++ adapter that acquires the original argv bytes. Lake builds each library with the package compiler arguments followed by the library arguments and converts an executable target to a library to build its modules. Giving the two producers the same compiler setting moves one line in the 18-line Lake file. All four fresh candidate executables are byte-identical to the existing tested release, SHA-256 `5d9fc6f49bd842b539f0569b330b86af32806cca57ff6b5d76a4f60e1424f523`. [Lake's compiler settings](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/lake/Lake/Config/LeanLib.lean#L229-L234) · [Executable modules](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/lake/Lake/Config/LeanExe.lean#L29-L51) · [Package change](package.patch)

With the release's Lean 4.36.0-rc2 AArch64 SDK on PATH, run `python3 -B replay.py package library-first` here. The other orders are `command-first`, `library-then-command`, and `command-then-library`. Use `release` to reproduce the previous Lake configuration. Each invocation builds a fresh Git archive, verifies the native, exercises both path forms and removes its temporary build. [Replay](replay.py)


An independent AArch64 replay gave the two libraries return values 17 and 29. Separate invocations that built the old shared target and then the executable selected 17. A single invocation requesting the old shared target first selected 29. Reversing the target order selected 17. With the setting at package scope, both joint target orders selected 17 and reproduced the full `5d9fc6f4` binary hash. The correction is committed at `b8363ae33`. [Source change](package.patch) · [Original eight builds and moved package](results.json).
