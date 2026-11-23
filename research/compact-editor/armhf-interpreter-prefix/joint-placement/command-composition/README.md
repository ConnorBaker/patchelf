# Command order for setting the interpreter and a previously absent RUNPATH

On compact editor `10298194e`, the literal arguments are `--page-size 4096 --set-interpreter INTERP --set-rpath PATH [--output OUT] FILE`. Both setters take nonempty literal names rather than `@file` indirection, and the input filename begins with a character other than a dash or is empty. A successful input read supplies the original bytes. No assumption is made about destination writability. [Actual parser and effect](../../../../../editor/Main.lean)

The actual command body is equal, as an `IO ByteArray` computation, to the following composition. Every pure stage is lifted with the ordinary `IO.ofExcept`, so its first error terminates the computation. [Checked equations](Command.suffix)

1. Check the original ELF header, then read the two-byte object type at offset 16. In this revision Lean evaluates that field read even though the SONAME options are absent.
2. Apply the public interpreter setter to the original with page size 4096.
3. Read dynamic names from those intermediate bytes. The hypothesis requires that **if** the setter and this read succeed, those names have no RPATH or RUNPATH occurrences.
4. Apply the public name insertion to those same bytes with tag 29, the requested path and page size 4096.

The proof uses definitional reduction of `IO.ofExcept` and congruence of its successful continuations. It preserves errors from either edit or the intermediate reader. A source-success argument must still establish that interpreter placement succeeds, the intermediate reader preserves the original absence, RUNPATH allocation succeeds, and every promised interpreter and dynamic observation holds on the **last** file. Equating the two commands by itself establishes none of those facts. [Placement and outstanding scope](../README.md)

The second theorem reaches the public `main`. If reading the input in world `w` yields `src` in world `w′`, executing that argv in `w` equals the ordinary edit, conditional publication and exception handler applied in `w′`. Supplying an output filename writes even for identical bytes. In-place operation writes only on change. A write can fail; the actual diagnostic and status branch and any failure while reporting an error remain in the equation. The parser proof covers the literal decimal argument by Lean kernel reduction of the same UTF-8 slice and fold, without a native oracle. [Literal page calculation](Digits4096.lean) · [Axioms](axioms.log)

On the tracked ARMhf no-RPATH executable, a 4,097-byte interpreter pathname failed with `unsupported interpreter resize`. With `--print-interpreter` enabled the original `/lib/ld-linux-armhf.so.3` plus a newline appeared on stdout. Without it stdout was empty. Neither run printed the requested RPATH or NEEDED output; both exited 1 and preserved the destination sentinel. [Input and executable hashes](bindings.json) · [Reproducible control](replay.py)

The original executable imports ten project Lean modules totalling 2,403 physical lines. The comparison adds 88 proof lines, a 16-line closed-literal module and one import line, giving 11 modules and 2,508 lines. The proof suffix is appended to the exact Main source so that the private parser and transformation retain their original definitions. The ordinary executable used for the controls is compiled without the suffix. The separate audit driver checks all 37 added declarations for unsafe constants and axioms outside Lean's standard three. [Audit source](Audit.lean)

From this directory, supply the Lean 4.29.1 SDK bin directory. With no other arguments the driver builds the frozen compact editor from Git in a temporary directory. An already verified build can be reused with `--product EDITOR/.lake/build/lib/lean --binary EDITOR/.lake/build/bin/patchelf`. The driver checks the ten imported source and interface hashes and both proof interfaces, runs a fresh kernel check, and executes both file controls. [Replay script](replay.py)

```sh
python3 -B replay.py "$SDK_BIN"
```

The measured type-returning alternative removes the second in-memory header read with an all-argv IO equality. The maintained optional-print theorem instead enforces an existing observable order with an identical native executable. [Type-returning comparison](returned-kind/README.md) · [Maintained print law and counterexample](print-phase/README.md)
