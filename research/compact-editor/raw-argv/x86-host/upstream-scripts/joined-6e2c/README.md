# The joined command on x86-64 Linux

The native x86-64 command from `6e2c9c9f8` passed 66 upstream stock tests, failed four and skipped five. C++ passed 70 and skipped five on the same restored guest files. All 74 distinct script verdicts for each editor agree with the c653 guest run. Automake counts one test twice in its 75 entries. The four Lean failures were `executable-page-growth.sh`, `invalid-elf.sh`, `shared-rpath.sh` and `strip-gap-rewrite.sh`. The guest used Linux 7.0.13, 4,096-byte pages, glibc 2.39, GNU binutils 2.42 and GCC 13.3. Both property runs used seed 2085591 and 25 iterations. The guest checked all 105 upstream test files before building its fixtures. The eight recorded original ELF hashes agreed across both runs and with c653. [Per-script results and input hashes](results.json.gz) · [Full guest serial](guest.log.gz) · [Earlier guest](../selected-c653/README.md)

Ubuntu’s shipped amd64 zlib distinguishes these releases. On c653 Lean refused both the combined SET and BUILD and a BUILD starting from upstream’s SET output. On the joined command both succeeded in the guest. The process found the original IBT/SHSTK property and build ID, read the same cache descriptor for `libc.so.6` as upstream and returned version 1.3 from the edited library. Starting from the unmodified library without a path, bare BUILD reproduced its original bytes. The tested input matched the library extracted from Ubuntu’s `zlib1g` archive at version `1:1.3.dfsg-3.1ubuntu2.3`. A separate GNU requester found the bundled library after its directory moved and failed to load `libz.so.1` when that provider was withdrawn. [Package source and historical refusal](../selected-c653/property/README.md) · [Runtime observer](../selected-c653/property/observe.c) · [Guest readings](results.json.gz)

A second GNU requester had one spare dynamic tag and no original search path. Both editors applied `--set-rpath '$ORIGIN/lib' --no-default-lib`, with and without `--no-clobber-old-sections`. Adding `--print-rpath` printed the original empty path and produced byte-identical output to the corresponding quiet command. Each result reported the new search path and NODEFLIB, bound the actual bundled zlib 1.3, and produced a `dlopen` error naming `libz.so.1` after withdrawal. The four output digests differed. This comparison checks the original print, the published path and flag, the provider and its withdrawal. [Guest cases](packed.sh) · [All four file hashes and loader results](results.json.gz)

The APPEND package exercised search order and file publication separately. Both editors first selected the resident provider returning 17, then selected the appended fallback returning 61 after the first withdrawal. Removing the fallback produced exit 127. An identity symbol rename through a hard link advanced mtime on both editors. C++ changed the bytes and Lean retained them. The application continued returning 61 after both writes. [Package source](../selected-1707/package.sh) · [Guest observations](results.json.gz)

## Build and replay

The x86-64 Lean executable has SHA-256 `5b50853e4a2253e077b4a3b61c36c50253b9ac18ce77509cafbb8c7db10c6f1c`. The guest checked this digest immediately before its stock suite. We traced the 18 modules in Lake’s actual link response and the C++ shim to `6e2c9c9f83f2262b1441191a0618f1922251935f`, compared their source hashes against Git and their generated compiler inputs against the cross build. The AArch64 build produced `262628ddedc55c485d3ab97cd26b327a50bb5ce002f395fad17ec5d1957b21d6`. The upstream C++ executable in the guest came from `2b4b49d36b62690860414dd127f567be4f1f3208` and has SHA-256 `6fadac31d6fac3c8c5acd36ee08921af756f36914dff7ce5bb63c1d6f00e925e`. [Compiler inputs and guest tool checks](results.json.gz) · [Cross build](../../cross_build.py)

To reproduce the run, prepare the five distribution inputs from the c653 property case. Keep `request.o` from its compilation. Add this directory’s `packed.sh` to the payload and append the following line to the original `probe.sh` with one blank line before it. [Package hashes and preparation](../selected-c653/property/README.md) · [Guest package check](packed.sh)

```sh
bash /distribution/packed.sh
```

Use the SDK, guest, cross sysroot, linker, compiler, BusyBox, kernel and QEMU identified in the receipt. In the recipe below the two directory names stand for the prepared payload and a fresh results directory. The earlier two-argument invocation still selects c653. [Guest environment](../selected-1707/replay.sh) · [Revision selector](../selected-c653/replay.py)

```sh
python3 ../selected-c653/replay.py PAYLOAD RESULTS 6e2c9c9f83f2262b1441191a0618f1922251935f
```
