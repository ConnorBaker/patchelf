# The stopping event of a raw symbol map

A producer supplied a valid rename and a blank line, then kept its pipe open. Upstream published the shared library and a fresh process called its renamed function, which returned 73. The selected Lean command at `78b0b97fa` waited for the producer to close. It also withheld an error after a complete invalid line. Three replacement readers delivered both the publication and the diagnostic while the producer remained open. A second map open on the very same pipe separates them. Only the reader using the host’s `std::ifstream` matched upstream on all three prefilled pipe layouts. [Public source and upstream package setup](../README.md) · [Exact native observations](stream-results.txt)

## What the public operation observes

Each map open starts with the pairs accumulated by preceding options. Each completed line either inserts its first two whitespace-delimited byte strings, stops at its first blank, or reports the first error. A missing second word precedes duplicate and version errors. A duplicate precedes a version error. EOF can finish the last unterminated line. An error after a successful open ends the map. The phase precedes changing or writing any ELF file. With a writer kept alive, or a reader that reopens a pipe, the input observation includes when the parser returns and how much input remains. The separate `@file` operand reads the stat-reported size. [Upstream option loop](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L3240-L3263) · [Stat-sized operand and shared pipe](../README.md)

The maintained symbol transformation already uses the original-byte `Std.HashMap ByteArray ByteArray`. Each candidate invokes the same Lean parser and the full ordinary ELF edit. They replace acquisition inside `readMap` and remove the unused whole-file reader and raw directory test. A directory can be opened for reading on Linux and reports an error on its first read, which ends this map. A missing or inaccessible raw pathname still fails during open with its original filename bytes. The source of the held-open success is the received newline and first blank or complete invalid line. All registered ELF source contracts are unchanged in scope. [Byte patch](byte.patch) · [POSIX line patch](getline.patch) · [Host stream patch](ifstream.patch) · [Real open and read failures](map_errors.py)

A raw handle and core `Handle.read 1` suffice for immediate recognition. Its C implementation uses buffered `fread`. Calling it with a large size on a pipe can wait for bytes beyond a complete line. Core `Handle.getLine` uses the appropriate terminating event but converts through `mk_string`. Our pinned Lean probe reads FF 78 FE 0A and returns EF BF BD 78 EF BF BD 0A. The newer release candidate uses the same conversion. The POSIX alternative applies `getline` to the `FILE *` created by the existing raw opener. It casts the handle exactly as the pinned runtime does. That dependency on the SDK’s handle representation belongs in the compatibility cost. The host alternative obtains one owned `std::ifstream` per open. The selected upstream build and that adapter use the same host C++ library. All map selection and duplicate/error ordering stay in Lean. [Pinned handle representation](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/runtime/io.cpp#L157-L163) · [Pinned read](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/runtime/io.cpp#L593-L614) · [Pinned getLine](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/runtime/io.cpp#L643-L666) · [4.37 RC](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/runtime/io.cpp#L658-L678) · [Raw encoding control](Line.lean)

## A second observer of the same stream

The test prefills one Linux pipe in one write, closes the producer, and only then starts the editor. Two consecutive `--rename-dynamic-symbols /dev/stdin` options open that pipe. The first byte is LF. Spaces precede the later `old_api new_api\n\n` row. The table gives the symbol a fresh process could call to get 73. The other symbol was absent.

| Byte offset of the row | Upstream | 78b0 | Core byte | libc getline | Host ifstream |
| ---: | --- | --- | --- | --- | --- |
| 4,095 | old | old | old | old | old |
| 4,096 | old | old | new | new | old |
| 8,191 | new | old | new | new | new |

At offset 4,096 the host filebuf requested 8,191 bytes and received all 4,113 on its first read. The map’s blank ended interpretation, leaving the row in the destroyed buffer. The two libc readers requested 4,096 and left the complete row in the pipe for the next open. The whole-file reader drained both packets regardless. GNU libstdc++ 13.3 headers use `_M_buf_size - 1` in this underflow path. Runtime libstdc++ was 14.2, glibc was 2.39, and upstream and the host candidate resolved the same libstdc++.so.6. The measured counts belong to this producer schedule and implementation. The host adapter delegates the choice to its library. A prefix law covering a single map action or an independent regular file accounts for successful transformations under the POSIX candidate. It does not imply equality of two consumers of one pipe. [Original and emitted ELF observations](readahead.py) · [Process read syscalls](stream-results.txt) · [GNU filebuf underflow](https://github.com/gcc-mirror/gcc/blob/releases/gcc-13.3.0/libstdc++-v3/include/bits/fstream.tcc#L324-L368)

Changing only the delivery order restores agreement among all three stream candidates. We insert a named FIFO open between the two stdin map arguments, supply a single LF to stdin, and wait for the FIFO to acquire a reader. Only then do we write the rename row to the still-open stdin pipe. Upstream and all three candidates reached the FIFO and eventually published the rename with the original producer still open. 78b0 could not reach it until EOF and kept the old symbol. [Gated producer and independent lookup](scheduled.py) · [Recorded outcomes](stream-results.txt)

Other checks cover a writer held open after blank, whitespace-only termination, a missing second word, a duplicate conflicting with a version suffix, and an explicit version error. A partial matching line waited and subsequently succeeded when the writer supplied two newlines. Each case ran with plain names and separately with FF and FE bytes inside exported and requested names. A distinct raw FD map pathname, an unterminated final line, ignored trailing words, read errors, denied paths, and directories were also exercised. The destination remained byte-identical to its sentinel on every parse error. A fresh loader checked old and new names on each successful package edit. [Source and loader controls](streams.py) · [Observed results](stream-results.txt)

## Source cost and time

| AArch64 ordinary command and proof distribution | Selected 78b0 | Core byte | libc getline | Host ifstream |
| --- | ---: | ---: | ---: | ---: |
| Physical lines of readMap excluding the native binding | 26 | 30 | 23 | 23 |
| Main module | 389 | 385 | 381 | 384 |
| Ordinary transitive Lean source | 4,121 | 4,117 | 4,113 | 4,116 |
| Additional product proof modules / direct clients | 646 / 2,340 | same | same | same |
| Native adapter / ordinary Lake file | 110 / 18 | 106 / 18 | 120 / 18 | 132 / 21 |
| Entire editor and direct proof package including its 119 support lines | 7,354 | 7,346 | 7,356 | 7,374 |

The common maintained regression adds 28 Python lines. The repeated-pipe comparison adds 17 more to the host variant. Its expectation comes from running upstream with the same payload. It skips a pair when the kernel cannot prefill the entire pipe. The selected package had 4,649 maintained Python lines. The resulting totals are 4,677 and 4,694. Its existing two Lake deprecation warnings in StringPool and Stack replayed. The comparison adds no theorem claiming a new stream model. [Selected cost and native hash](../../../../resolution-note/repeat/direct-bounded-rename.json) · [Held-open regression](tests.patch) · [Second-open regression](reuse-test.patch) · [Cold closure checker](cold.py) · [Bound native hashes and 33 elaborated statement fingerprints](verified.json)

We fed the ordinary executable 50,001 unique rows totaling 2,200,016 bytes. Exactly one key occurred in the input shared library. All eight rounds of each publication were reopened in a fresh process and returned 73 under the new name alone. Modes ran in rotated order on one CPU. The following are medians of the seven warmed wall-time samples in milliseconds on this machine.

| Operation | Upstream | 78b0 | Core byte | libc getline | Host ifstream |
| --- | ---: | ---: | ---: | ---: | ---: |
| Parse map, then report version | 32.84 | 72.59 | 113.57 | 61.98 | 56.25 |
| Parse map, publish ELF | 32.09 | 73.24 | 113.93 | 62.23 | 56.90 |

We also generated maps from the actual exported spellings of Ubuntu zlib (102 keys, 2,455 bytes) and libcrypto (5,367 keys, 223,384 bytes). We transformed zlib using every export and changed one spelling. The original answered `"1.3"` only under `zlibVersion`; the emitted files answered only under `zlibFreshApi`. The three candidates and selected Lean editor emitted identical zlib bytes. The libcrypto run measured full option parsing. Timing samples for the small maps were collected in separate runs with concurrent machine work. [One-live-target measurements](large.py) · [Installed package test](map_package.py) · [Hashes, wall and CPU times](package-results.txt)

For this Ubuntu build the host-stream adapter matches every collected shared-pipe outcome. Its cost is 20 maintained implementation lines and two new runtime dependencies, libstdc++.so.6 and libgcc_s.so.1. It obtains the C++ library from the same compiler that compiled the wrapper. The pinned Lean linker’s bundled libc++ did not resolve the host std::ifstream symbols. A platform using a different C++ runtime requires its own build binding. The two smaller readers solve early stopping on an independent map and have a measured shared-resource mismatch. These results cover one library/toolchain and concrete native workloads. No official suite is part of this research comparison.

## Verification and reproduction

The prior native was c0cd89c792a3bcf487f6bdab3e6fd0c58be0b665003da4a8d60d67095d7d604a. The core byte, POSIX and host-stream builds were 114741a188e370adf9ddabafcac70e057e1110a217d13e38ce0b135f1be8cacf, ab289ac0db87d325c4758ab9754951a3d9b894d3c43beb688e8e5fe4fdcd5220 and c3b969a48655184c71b58ea768010af0bac5f9d12e11f64aba2e86118ad364b6. The configured upstream native e8978f5b6a0ac333c04b5e4c7a0d06ed6c5cb98438014ae63195ecd950f26168 came from upstream commit 2b4b49d36b62690860414dd127f567be4f1f3208. Run the scripts against these actual executables.

```sh
python3 -B cold.py RESEARCH_REPO THIS_DIRECTORY PINNED_BATTERIES_REPO
python3 -B streams.py UPSTREAM PREVIOUS CANDIDATE
python3 -B map_package.py UPSTREAM PREVIOUS CANDIDATE
python3 -B map_errors.py UPSTREAM PREVIOUS BYTE GETLINE IFSTREAM
python3 -B readahead.py UPSTREAM PREVIOUS BYTE GETLINE IFSTREAM
python3 -B receipts.py UPSTREAM PREVIOUS BYTE GETLINE IFSTREAM
python3 -B scheduled.py UPSTREAM PREVIOUS BYTE GETLINE IFSTREAM
taskset -c 5 python3 -B large.py UPSTREAM PREVIOUS BYTE GETLINE IFSTREAM
```

Each source patch applies independently atop 78b0. Apply tests.patch after the desired implementation and reuse-test.patch after tests.patch for the host variant. The direct regression calls editor/tests/rename.py through the existing comparison harness. The research cold checker uses fresh editor archives, the pinned SDK and a clone of the pinned Batteries commit. The test scripts use AArch64 Ubuntu package locations, GCC, the native loader and GNU tools. Run the permission case as an unprivileged user. For the encoding control, pass Line.lean a file containing FF 78 FE 0A under `lean --run`.

An initial native POSIX trial wrapped its infallible BaseIO result in an IO success box. The generated Main.c instead passed the result directly into ByteArray.toList. That binary consumed unbounded memory while interpreting the invalid object. We terminated the trial, corrected the return to its unboxed array, and reran all tests and measurements. Its outputs are excluded. Only the corrected native hash above was cold-authenticated. The native host trial initially produced undefined std::ifstream symbols under default linking and when passing bare -lstdc++. Asking the host compiler for the matching library fixed both. [Failed native controls](failed-controls.json) · [Corrected FFI and bindings](getline.patch) · [Build binding for host ifstream](ifstream.patch)

The private archive and its nested builds were removed after checking live consumers and incoming links. The final archive occupied 137,228,288 allocated bytes. [Teardown receipt](teardown.json)
