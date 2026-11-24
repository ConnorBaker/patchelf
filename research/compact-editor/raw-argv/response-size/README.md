# Which bytes does an option's response file supply?

The pinned source also uses this read for positional ELF inputs and for SHRINK with a 52-byte cutoff. Rename maps have their own line reader. Testing each role revealed a smaller independent change and a provider-selection difference that reaches a running package. [Provider, input and map comparisons](providers.md)

On an AArch64 GNU package, setting RUNPATH from a named FIFO or piped `@/dev/stdin` leaves an empty RUNPATH upstream. After moving the package, its executable loses the provider and exits 127. The selected Lean editor takes the payload from the stream, finds the provider in the relocated directory whose name ends with byte FF, and exits 37. Our size-bounded candidate matches upstream on both. With a pipe, the parent can still read all twelve payload bytes after the bounded commands exit. The selected command consumes them. [Original package](../replay.py) · [Assertions, including remaining stdin](replay.py) · [Recorded observations](observed.txt)

| Response to `--set-rpath` | Upstream 2b4b49d36 | Selected Lean | Bounded Lean candidate |
|---|---|---|---|
| Regular file named with byte FF, containing `$ORIGIN/dir` followed by FF | 12 bytes, exit 37 | same | same |
| Empty regular file | 0 bytes, exit 127 | same | same |
| Large regular file with working directory first | 92,012 bytes, exit 37 | same | same |
| Named FIFO ending in byte FF | 0 bytes, exit 127 | 12 bytes, exit 37 | 0 bytes, exit 127 |
| Pipe passed as `@/dev/stdin` | 0 bytes, exit 127 | 12 bytes, exit 37 | 0 bytes, exit 127 |
| Regular file redirected to the same `@/dev/stdin` | 12 bytes, exit 37 | same | same |

The public command printed the original RUNPATH on each of the 18 successes, then we queried the emitted file and ran it from the moved package. A separate successful SHRINK through a raw provider pathname exercised the shared header opener on each command. [Test program](replay.py)

## The two file observations

The published upstream command calls `stat(path)`, opens the pathname, reads up to the reported size, then requires the number read to equal that size. A zero size still requires a successful open. An option whose operand starts with `@` receives the returned bytes. The manual describes this as using the contents of an external file. Neither the parser nor this file reader grants `-` any special stdin meaning. [Argument decoding](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L3065-L3073) · [Bounded read](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L187-L215) · [Manual](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/patchelf.1#L165-L169)

The selected Lean command already uses core for both encodings. `IO.FS.readBinFile` does an initial metadata-sized read and continues to EOF. The raw-name adapter opens an OS byte pathname and calls `Handle.readBinToEnd`. Both compute the stream observation. Core `Handle.read n` supplies the bounded observation and returns immediately for zero. The caller must compare the resulting size to the requested one. `FilePath.metadata` takes a Lean text pathname. The positive raw-FF case still needs an OS boundary that accepts the original bytes. The same relevant semantics appear at 4.30.0, the pinned 4.36.0-rc2, 4.36.0 and 4.37.0-rc1. [Core 4.30](https://github.com/leanprover/lean4/blob/d024af099ca4bf2c86f649261ebf59565dc8c622/src/Init/System/IO.lean#L1208-L1222) · [Pinned read and EOF loop](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/Init/System/IO.lean#L1208-L1222) · [Bounded primitive](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/runtime/io.cpp#L593-L614) · [4.36.0](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/System/IO.lean#L1208-L1222) · [4.37.0-rc1](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/Init/System/IO.lean#L1215-L1228)

The research patch reads option files through core `Handle.read` on one shared byte-path opener. Provider header inspection uses that primitive for its 52-byte prefix, retiring its dedicated C++ buffer and `fread`. Reading a rename map or a positional ELF still follows its existing file action and proof hypotheses. The response-file phase belongs to option decoding, before printing, transforming ELF or publishing. [Applicable patch](candidate.patch) · [Selected parser and file action](../../../../editor/Main.lean)

## Errors and source cost

On a missing raw name, a raw file lacking read permission and a directory, the candidate and upstream failed before printing and preserved a preexisting destination. They emitted the same byte-exact diagnostic, including the original FF filename byte and the phase that failed. The earlier editor already matched the missing-name diagnostic. Linux sysfs adds a fourth case. Its online CPU list reports size 4096 and returns fewer bytes. The older Lean command accepted them and wrote the output. Both bounded commands refused. Thus checking only whether the file is a FIFO would miss a changed file action. [Checks](replay.py) · [Diagnostics](observed.txt)

A preceding `--rename-dynamic-symbols DIRECTORY` refutes full error-message equivalence even for this same short read. Upstream says `Success` without the preceding option and `Is a directory` with it. Its exception formats the current C library `errno` after comparing the byte counts. The candidate reports the fresh-process spelling in both. A separate attempt to sample Lean's live `errno` likewise produced `Success` in both after correcting its native signature. The initial infallible FFI trial returned a boxed IO result where Lean expected a string and crashed; we excluded it from every receipt. Several other IO error constructors fall back to Lean's rendering. Changed or replaced files between stat and open, and signal-interrupted reads, were outside the native replay. [Map phase](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L3236-L3261) · [Error construction](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L171-L178) · [Paired control](observed.txt)

Against 956abffa8 the patch costs **12 more physical lines** across the editor and direct proof package. The ordinary Lean closure grows from 3,872 to 3,893 lines, the C++ adapter shrinks from 123 to 114, and the proof sources and Lake support have no delta. The charged 6,125-line editor and direct proof package becomes 6,137, before this research regression. The ordinary native and `editor/proofs/check` both built, including its fresh kernel check. No full official suite was run for this candidate. This comparison supports a concrete choice between preserving existing piped package workflows and matching upstream's bounded operand. It provides no size-neutral or whole-suite claim. [Measurements and source inventory](../../../current-plan.json) · [Patch](candidate.patch)

## Reproduction

Use private archives for upstream `2b4b49d36` and the selected editor at `956abffa8`. Save the selected executable before applying the patch to the editor archive, run `lake build patchelf` in `editor`, and run `editor/proofs/check` with Lean 4.36.0-rc2. On Linux with readable `/sys/devices/system/cpu/online`, run the following from this directory as an unprivileged user. The script imports the existing GNU relocatable package and cleans its temporary directory.

```sh
python3 -B replay.py ../replay.py /path/to/upstream/patchelf /path/to/selected/patchelf /path/to/candidate/patchelf
```

The AArch64 replay used GCC 13.3.0, GNU ld 2.42 and glibc 2.39. SHA-256 binds each result to its executable. The private upstream was built with `g++ -O2 -std=c++17 -DPACKAGE_STRING='"patchelf 0.19.3"' src/patchelf.cc`.

| Executable | SHA-256 |
|---|---|
| Upstream | `26040be3cd2974b5e1d524c9786ae4182f7a0e8a42e8795c40e750c9244cddeb` |
| Previous selected | `191d75646afe37180905e5d307a669239c091969dfe9ebf450fd9cff87e4c338` |
| Size-bounded candidate | `3d47c3a6f25b433f29378c312ced5adaef2465350b501ce87058ad744345ffb1` |
