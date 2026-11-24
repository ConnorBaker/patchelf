# Shrinking a search path and recording resolution candidates

Keep the two provider queries distinct. An absolute raw-byte path with a readable, wrong-machine first library and a usable second library distinguishes them in a running process. Both editors' shrinks retain the second directory alone, and the guest prints `provider 31`. Both cache builders record both readable candidates in order, and the guest reads that descriptor from its own PT_NOTE. Replacing the shrink query with the cache's first readable match would retain only the wrong library. A real file set to that path failed to start with status 127. [Replay](replay.py) · [Native program](../../../editor/tests/resolution_note.py)

A genuine x32 DSO gives the same class distinction. Both it and native x86-64 liblzma use machine 62. Nix x86-64 XZ Utils 5.8.4 ran with the x32 directory first and the native liblzma second. Upstream master SHRINK retained the x32 and glibc directories. The edited guest exited 127 with “wrong ELF class: ELFCLASS32”. Lean retained the native liblzma and glibc directories. The guest printed both version lines and exited 0. [Selected provider reader](../../../editor/Editor/SearchPath.lean) · [Upstream machine comparison](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1748-L1766)

To replay in a temporary directory, use the installed `XZ` and `Q` from the [Nix package runner](../raw-argv/x86-host/upstream-scripts/resident-7913/package.py), editor `dcf73c108`, upstream `2b4b49d36` and the Lean 4.36.0-rc2 SDK bin directory.

```sh
set -eu
mkdir x32
echo 'unsigned int lzma_version_number(void) { return 50080042U; }' > version.c
"$sdk/clang" --target=x86_64-linux-gnux32 -ffreestanding -fPIC -c version.c -o version.o
"$sdk/ld.lld" -m elf32_x86_64 -shared -soname liblzma.so.5 -o x32/liblzma.so.5 version.o
"$cpp" --set-rpath "$PWD/x32:$("$lean" --print-rpath "$XZ")" --output original "$XZ"
"$Q" ./original --version
"$lean" --shrink-rpath --output lean-xz original
"$cpp" --shrink-rpath --output upstream-xz original
"$Q" ./lean-xz --version
"$Q" ./upstream-xz --version
```

| First search position | Shrink at upstream 2b4b49d | Shrink at compact e9b1ef486 | Cache at both |
|---|---|---|---|
| A working library in a directory containing byte 0xff | Keeps the raw directory, guest returns 31 | UTF-8 conversion fails and the original destination survives | Records the raw candidate and the next candidate, guest returns 31 |
| Readable library with different e_machine | Keeps the next compatible directory | Same | Records both, guest returns 31 |
| Readable ELF with EI_CLASS changed from 2 to 1, same e_machine | Keeps only the first; the original worked via the second, edited guest exits 127 | Same | Records both, guest still returns 31 |
| Empty first directory | Keeps the next provider | Same | Records the second candidate |
| First provider only seven bytes long | Refuses, destination survives | Same file result and a diagnostic including the pathname | Records the readable file; the guest fails to start |
| Regular file used as a directory | Fails on ENOTDIR | Same file result, different diagnostic text | Records the component as a deferred search hint; guest uses the next provider |

Upstream shrink reads up to 52 bytes. It checks ELF magic, EI_VERSION and admissible EI_CLASS independently of the requesting file's class, then compares the e_machine bytes. The cache calls access(R_OK) on each searchable pathname and also records deferred directories. A regular readable file need not contain an ELF header. Upstream wraps semantic header errors in SysError using the current errno. With an absent first candidate followed by a short file and then a genuine provider, upstream shrink retained the genuine provider while compact refused at the short file. [Upstream readFile and getElfType](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L180-L249) · [Shrink](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1725-L1776) · [Cache predicates](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2420-L2456)

Compact already shares raw colon splitting. Its cache FFI returns a Boolean from access/stat and carries neither the 52-byte prefix nor the reason open/read failed. Lean 4.29.1's ordinary FS.Handle.mk accepts FilePath backed by String. A raw-byte open/read could fix the lost 0xff case, but the existing cache predicate supplies no such operation to reuse. The general editor header check additionally inspects EI_DATA, e_type and ELF64's full header length. Substituting it would change shrink admission. This comparison produced no matched-cost replacement patch. [Search path](../../../editor/Editor/SearchPath.lean) · [Resolution search](../../../editor/Editor/ResolutionSearch.lean) · [POSIX bridge](../../../editor/Editor/output.c) · [Header check](../../../editor/Editor/Header.lean) · [Lean FS.Handle.mk](https://github.com/leanprover/lean4/blob/v4.29.1/src/Init/System/IO.lean#L788-L795)

Run `python3 replay.py UPSTREAM COMPACT` on native AArch64 Linux with GNU cc and glibc. The executable probes used upstream SHA-256 `48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261` and compact `e6aa9b24a1b21d396cf3498bc4b7b0c8843bcb9d383b90574c1b74e01fcae0d5`. Each process clears LD_PRELOAD and LD_LIBRARY_PATH. The original and emitted tests exercise dynamic library selection and the real program's note reading. They do not require the system loader to consume the resolution note as a search policy. [Test](replay.py) · [Selected binary binding](../../current-plan.json)

The earlier integrated Lean implementation already has a bounded POSIX byte-path header reader. Its C helper validates the terminator, stats the file, reads the bounded prefix and reports OS errors. Its Lean caller keeps the original name bytes for the open and uses a decoded name for diagnostics. That is a concrete route to raw SHRINK support in this compact command. The ELF class and machine election still belongs to the caller. A readable-file query cannot replace the header. The earlier receipt and source belong to a different executable. [Earlier raw-header helper](../../../lean/ffi/posix.c) · [Earlier caller](../../../lean/Patchelf/Elf/ShrinkPath.lean) · [Recorded package and costs](../../production-cli-parity/shrink-source/README.md)

## Class-sensitive shrink experiment

When a provider's raw e_machine field matches, the [class-only change](identity.patch) also requires EI_CLASS to equal the requesting ELF's class. This runs after all existing path, IO and malformed-header checks. Relative-component handling, cache construction and the order of the remaining NEEDED probes stay in their existing functions. Skipping a wrong-class match can reach a later directory, including a later IO error. The candidate changes five existing lines and adds five replacements. Both the ordinary closure and its two changed files keep their physical line totals (3,215 overall, 262 in Main and 53 in SearchPath). This is a source experiment against e9b1ef486. [Source patch](identity.patch) · [Tests](replay.py)

A linked AArch64 main requires the private provider by SONAME. The test puts a copy in the first directory and a compatible one in the second. The following values come from fresh processes under glibc 2.39. “31” is the value actually returned by the shared library, and “127” is the loader's process exit code. The requesting program's ELF identification stays fixed.

| First provider, relative to a working ELF64LE library | Original guest | Upstream / selected e9 shrink | After class-only shrink | After class-and-data shrink |
|---|---:|---:|---:|---:|
| Unchanged | 31 | 31 | 31 | 31 |
| Flip EI_CLASS only | 31 | 127 | 31 | 31 |
| Flip EI_DATA only, same raw e_machine | 127 | 127 | 127 | 31 |
| Flip EI_CLASS and EI_DATA, same raw e_machine | 31 | 127 | 31 | 31 |
| Flip EI_DATA and reverse e_machine bytes | 31 | 31 | 31 | 31 |

The guest's original loader caught the wrong class and continued to the second directory, also when EI_DATA disagreed. With only EI_DATA changed and machine bytes still matching, it stopped with `ELF file data encoding not little-endian`. The [rejected two-field filter](class-data.patch) removed that original failure. The class-only candidate fixes the demonstrated loss of a working fallback with a smaller condition. The replay checks the exact resulting search path and the unedited guest's outcome. It also checks a relative component, raw 0xff refusal, malformed headers, error ordering, and unchanged resolution-note results. This establishes these outcomes under the tested loader and input family. It does not classify all dynamic-loader failures or ABI compatibility. [Native comparison](replay.py)

GNU as/ld separately produced real AArch64 ELF32 and ELF64 shared requesters, each little- and big-endian. For each, the first provider's EI_CLASS and EI_DATA were varied independently. The corrected public command kept the second directory for wrong class, and the first for unchanged class. These are file-level checks on all four formats. The execution comparison above is the native ELF64LE package. [Cross-format controls](foreign.py)

For a source rebuild, extract `git archive e9b1ef486 editor` into a fresh directory, apply `identity.patch` with `patch -p1`, and use the pinned Lean 4.29.1 `lake build patchelf` under its editor directory. For the rejected comparison, repeat on an original extraction with `class-data.patch`. From the present packet run `python3 replay.py UPSTREAM ORIGINAL CLASS_ONLY [CLASS_AND_DATA]` and `python3 foreign.py UPSTREAM ORIGINAL CLASS_ONLY [CLASS_AND_DATA]`. The class-only native SHA-256 is `065ffe7c0dac28d5cb864fa5360ebc483da7ca662af6b0bcb0123a7f6a622e91`. The class-and-data SHA-256 is `3b2e4b006605a073de60911ecc297e664129fa871b6931ea76a3a7b28dabc202`. No product or suite receipt was changed. [Compared native program](../../../editor/tests/resolution_note.py)


## Which provider survives a change of working directory?

On AArch64 glibc, `:/absolute` searches the process’s working directory before the absolute directory. An executable linked to one basename called three providers returning 17, 41 and 29 when started in three different directories. The prior compact command and pinned C++ both shrank this path to the absolute directory. All three processes then returned 29. The selected command `7dbec484b` retains the empty component on an unrestricted SHRINK. The same three processes again return 17, 41 and 29. Replaying `cwd.py UPSTREAM PREVIOUS SELECTED` exercises eight source paths. The earlier Lean function also has a kernel-checked counterexample with a total pure probe, duplicate needed names, and no filesystem or change of working directory. The separate filter lemma characterizes the real pending-list length test for any total probe and list. A general first-provider theorem for the public file edit remains open. [Native replay](cwd.py) · [Counterexample and filter lemma on fb71b88e9](FirstProvider.lean) · [Selected executable](../../../editor/Editor/SearchPath.lean)

An empty RUNPATH disables this search, whereas a colon searches the working directory. When only one original empty component survives, the new renderer produces `:`. A literal dot has its own observable spelling. On the tested glibc, colon and double colon produced one relative lookup of the basename, while a dot produced one lookup with a leading `./`. A subsequent BUILD reads the emitted path afresh. A colon contributes two deferred positions to the resolution note. The claimed retention concerns first-provider results in the measured working directories. It does not require the old note descriptor, search spelling, or number of syntactic positions to survive a requested shrink. The loader bypasses RUNPATH for a slash-bearing DT_NEEDED. [Component selection](../../../editor/Editor/SearchPath.lean) · [Ordered cache construction](../../../editor/Editor/ResolutionSearch.lean)

A nonempty allowed-prefix list changes the request. On `:/authorized` with only that directory allowed, the upstream and selected commands publish the absolute directory and call its provider. The rejected unconditional rule kept the unrequested working-directory provider. A literal dot remains eligible as an explicitly spelled relative component. A leading empty token *inside the prefix list* can match every spelling, after which the old algorithm actually tests its provider path. The final command uses the original component scan and rendering for restricted requests. Omitted and normalized-empty prefix lists both mean unrestricted search. This decision adds three ordinary Lean lines against fb71b88e9. [Selected patch](empty-elements.patch) · [Rejected alternative](unfiltered-empty.patch) · [Original parser and filter](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1725-L1776)
