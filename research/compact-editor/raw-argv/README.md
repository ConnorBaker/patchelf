# POSIX argument bytes select the package provider

A GNU executable linked to `libraw_arg_provider.so` initially exits 17. Its two other providers live in sibling directories named `dir ff` and `dir ef bf bd` (spaces separate hex bytes). The latter filename contains an actual U+FFFD. On Linux/AArch64 the selected Lean command exits zero for a direct SET to the first directory, but the moved executable loads the second provider and exits 53. The upstream command loads the requested provider and exits 37. A binary response file with an ordinary filename changes the result. [Consumer and assertions](replay.py)

| Request for RUNPATH after moving the package | C++ 2b4b49d36 | Lean 49fcd39bf and 1f43e6e48 | UTF-8-qualified comparison | Raw-word candidate |
|---|---:|---:|---:|---:|
| Direct `$ORIGIN/dir ff` | 37 | 53 | refuses before output | 37 |
| Response file containing those bytes | 37 | 37 | 37 | 37 |
| Direct or indirect `$ORIGIN/dir ef bf bd` | 53 | 53 | 53 | 53 |

Each successful row ran bare and with `--print-rpath`. The latter printed the original path before the edit and produced the same file. Withdrawing only the raw-named provider changed every 37 to loader failure 127 and left every 53 intact. Fresh SONAME bytes show the same distinction. A raw positional filename, a raw response-file filename and a raw symbol-map filename can all select an independently existing valid-UTF-8 neighbor. A raw output filename can create the other spelling. The proof obligations for an ELF read begin **after** this process and filesystem selection. [Replay](replay.py)

## The boundary

Lean's compiler emits a C main taking `argc,argv`, runs `lean_setup_args`, then calls `lean_run_main` with a callback that constructs the list using `lean_mk_string(argv[i])`. The runtime validates UTF-8 and replaces ill-formed sequences. A Lean-level test of the resulting `String` cannot distinguish these two actual requests. I checked the generated entry sources at v4.36.0-rc2, v4.36.0, v4.37.0-rc1 and local master 84c7f508. The public `FilePath` stores a `String`. `IO.FS.readBinFile` supplies binary **contents** for that path. I found no raw native argv getter or byte-path replacement for this file API in Init/Std at those revisions. The RFC's conversion signatures also use String. [Pinned compiler](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/Lean/Compiler/LCNF/EmitC.lean#L1091-L1140) · [Pinned runtime](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/runtime/object.cpp#L2060-L2092) · [4.37 compiler](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/Lean/Compiler/LCNF/EmitC.lean#L1105-L1146) · [4.37 FilePath](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/Init/System/FilePath.lean#L26-L33) · [4.37 IO.FS](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/Init/System/IO.lean#L1213-L1230) · [Std.Path RFC](https://github.com/leanprover/lean4/issues/13922)

The positive candidate uses one interpretation of each argument. A recognized ASCII flag selects an operation. ELF string operands retain their bytes. A leading `@` causes file reading only in the operand roles where the upstream parser supports it. `--replace-needed` consumes literal names. `--rename-dynamic-symbols` receives a pathname. Input, output, map and response paths carry their exact POSIX spelling. Text paths still use the existing core binary read and existing write effect. The raw path uses a NUL-terminated buffer at the syscall, validates the full length, and shares the same POSIX output loop. The executable proof client can still invoke `main : List String → IO UInt32`. The new law identifies it with the real Lean byte entry after UTF-8 encoding on all such lists. Kernel validation covers that Lean equation. The native argv copy and OS effects have empirical and source evidence. [Candidate](raw.patch) · [Original upstream parsing](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L3065-L3074) · [Pin of the distinct option roles](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L3125-L3231)

The target-local C compiler define redirects the generated `lean_run_main` call while keeping normal Lean/libuv setup, runtime initialization, main-thread setup and finalization. The function receiving C words passes their lengths and bytes into standard Lean ByteArrays. No procfs, Darwin-specific argv getter or global state is involved. This was executed on Linux/AArch64. The pre-existing editor already requires POSIX open/write/stat and binary ELF. Other POSIX systems require a build and process test. Windows has a native wide command-line interface and different quoting semantics. The present test gives no coverage there. [Lean startup](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/runtime/libuv.cpp#L27-L46) · [Runtime entry ABI](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/include/lean/lean.h#L3809) · [Windows API](https://learn.microsoft.com/en-us/windows/win32/api/processenv/nf-processenv-getcommandlinew)

## Competing interpretations and cost

Physical source lines include blank lines and comments. The 17-module ordinary command closure is authenticated against the source pin. Separately maintained file-proof clients require their own re-elaboration and are excluded from these ordinary totals.

| Actual implementation | Main closure (Lean) | POSIX adapter | Lake | Total |
|---|---:|---:|---:|---:|
| Initial selected 49fcd39bf | 3,657 | 66 C | 16 | 3,739 |
| UTF-8-qualified on 49fcd39bf | 3,664 | 87 C | 17 | 3,768 |
| Newer selected 1f43e6e48 | 3,672 | 66 C | 16 | 3,754 |
| Byte entry, shared handle reader on 1f43e6e48 | 3,722 | 123 C++ | 17 | 3,862 |
| Byte entry, buffered C reader on 1f43e6e48 | 3,722 | 141 C | 17 | 3,880 |

The qualified comparator adds 29 ordinary lines plus its independent 15-line theorem client. Core `String.fromUTF8?` and `List.mapM` suffice to prove that a valid argv invokes the original `main` action. The native comparison refuses invalid argv even after `--help` and cannot perform valid POSIX requests for the raw filename. The positive candidate keeps the informational short-circuit. Equivalence to every behavior of the previous editor even on an all-text argv is false: `--output @file original` can read an invalid-UTF-8 output filename from a perfectly ordinary response filename. The positive publishes to that filename. Both earlier selected editors explicitly refuse it. [Qualified candidate](qualified.patch) · [Kernel proof](Qualified.lean) · [Comparisons](replay.py)

The 18-line difference between the two positive adapters buys use of core `IO.FS.Handle.readBinToEnd` and Lean's FILE handle finalizer. Although `lean::io_wrap_handle(FILE*)` is declared `LEAN_EXPORT` and the recovered release exports it, its header is in the runtime source rather than the installed public C headers. The measured C++ binding forward-declares exactly that function. A preliminary use of system `std::string` also demonstrated a real host libstdc++ versus SDK libc++ linkage difference; the final adapter builds its error strings with the public Lean C functions. The C-only comparison avoids both a C++ binding and the internal-handle dependency. It maintains its own POSIX read loop, with growth, cleanup and EINTR handling. Both tested implementations read a FIFO response through EOF on a raw pathname, as core Lean reads streams on ordinary pathnames. The pinned C++ command sees the FIFO's zero stat size and sets an empty path. The positive's upstream parity evidence concerns regular package files. [C-only increment](c-only.patch) · [Pinned handle declaration](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/runtime/io.h#L19-L24) · [Core read through EOF](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/Init/System/IO.lean#L981-L1003)

Further controls check missing input/response/map diagnostics byte-for-byte, raw output open failure, write failure on /dev/full, direct compound print-before-NEEDED-replacement with NODEFLIB in both old-section modes, an actual exported symbol from each of two map files, and raw names in debug output. POSIX argument strings cannot contain an interior NUL. The claim does not extend to arbitrary NUL-containing response-file contents as filenames. The current candidate explicitly preserves ordinary text IO.Error reporting via the original string stream method. A genuine byte diagnostic uses the binary stream. [Replay](replay.py)

The process evidence selects byte words at the OS entry and typed decoding by argument role. The handle-based realization adds 108 ordinary lines at the measured product. A project depending only on the recovered SDK's public C headers can make the same regular-file edits for 18 more lines. Neither route makes the editor smaller. Neither the `mainBytes_text` equation nor the named-address ELF theorems independently certify the C runtime, syscall, or arbitrary error message. Existing ABI-name and malformed rename-map diagnostics still format some ELF values through Unicode. Testing the binary spelling of every such diagnostic would require separate evidence. [Source and tested public family](raw.patch)

## Reproduction

Use Lean 4.36.0-rc2 from the current editor pin. All commands below use disposable directories. Set `R` to the research repo, `CPP` to the built pinned upstream executable and `OLD`/`NEW` to the two normal selected Lean binaries. The comparator’s normal binary on this compiler/target is `0b2ca2fbe1b03b694c3cb8812148b4439c6c7243702336321ba1c6fceb0272d0`. The C-only comparator is `6a537d33b94bd10d14b7e3772af6210606d1235701e51d74ef2174c5b3fb06be`.

```sh
set -eu
P="$R/research/compact-editor/raw-argv"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/raw" "$work/qualified"
git -C "$R" archive 1f43e6e48:editor | tar -xC "$work/raw"
git -C "$R" archive 49fcd39bf:editor | tar -xC "$work/qualified"
(cd "$work/raw" && git apply "$P/raw.patch" && lake build patchelf)
(cd "$work/qualified" && git apply "$P/qualified.patch" && lake build patchelf)
mkdir "$work/check"
cp "$P/Qualified.lean" "$work/check/"
printf 'import Main\n#print axioms mainBytes_text\n' > "$work/check/PublicBytes.lean"
(cd "$work/check" &&
 for proof in Qualified PublicBytes; do
   if test "$proof" = Qualified; then lib="$work/qualified/.lake/build/lib/lean"; else lib="$work/raw/.lake/build/lib/lean"; fi
   LEAN_PATH="$lib" lean -DwarningAsError=true -o "$proof.olean" "$proof.lean"
   LEAN_PATH="$lib:$PWD" leanchecker --fresh "$proof"
 done)
python3 "$P/replay.py" --selected "$OLD" --baseline "$NEW" --upstream "$CPP" \
  --qualified "$work/qualified/.lake/build/bin/patchelf" --positive "$work/raw/.lake/build/bin/patchelf"
(cd "$work/raw" && git apply "$P/c-only.patch" && lake build patchelf)
python3 "$P/replay.py" --selected "$OLD" --baseline "$NEW" --upstream "$CPP" \
  --positive "$work/raw/.lake/build/bin/patchelf"
```

Measured binaries were `0b18c72336c405ec9f907a55503f42d0c19ff87dd5994edd86f63768dd6b44cc` (old selected), `7191196aa27d03d6558fcc61a92210c07d164ac556e6dd1fb9421fe26c1d33f1` (newer selected), `48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261` (C++), and `9cd7ed32243e161e271749a760ea1f6cdd99808005104bfe444d259ee072503d` (qualified).
