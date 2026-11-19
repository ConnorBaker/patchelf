# Compact cache placement on the large-BSS executable

The source is the AArch64 ELF64 little-endian 73,112-byte executable with SHA-256 `c533caae11af46785fab6108204f54203ce85a8a40f30b8ec5fb06840f2a1d5f`. Its embedded run path must resolve the same library candidates as it did when the reference cache was built. The candidate source commit is `69cfff8cef54f136bc243fe68e998a1f1d9b3142`. The verified candidate binary has SHA-256 `64706bda613f7d6d8e184f9de955469b10ca7e4f9624303931648111c5c2a27b`. Supply the source, the candidate executable, the previous cache-bearing output, a directory containing the native fixture dependencies, and an empty writable directory for results. The host must run native AArch64 ELF and provide a C compiler.

```sh
cc -O2 -shared -fPIC ../observe.c -o "$RESULTS/bss.so"
python3 review.py --candidate "$CANDIDATE" --source "$SOURCE" \
    --reference-output "$OLD_CACHE" --libs "$LIBS" \
    --observer "$RESULTS/bss.so" --report-dir "$RESULTS"
```

The program's return status is 46. The existing BSS observer checks the complete auxiliary-vector table against the mapped bytes and reads all 16 MiB of BSS. The independent cache-note observer follows the new section reference, the actual PT_NOTE, and its sole read-only LOAD, then compares the selected bytes with the file. Source and output have the same previous section records and file-backed section payloads except for the relocated, extended section-name table. Source LOAD page coverage, projected PHT/NOTE bytes and effective mapping flags are checked at 4, 16 and 64 KiB. Native execution used a 4 KiB kernel. The harness grants execute permission to the separately named output before launching it. The unchanged descriptor is a byte-level compatibility check. A patched Nix loader consuming that descriptor was outside this experiment.

The two failure controls cover one nonzero proposed table byte and a zero byte declared to a file-backed section. Both force the previous placement and still execute. The cost of that fallback on this source is 16,977,336 output bytes.

`PageBoundControl.lean` exercises the production placement functions on typed rows with declared 4 KiB alignment and 64 KiB-compatible displacements. The selected RX tail lies on a 64 KiB page that a later R LOAD maps. The compiled result distinguishes all three page choices. From the production package's lean/ directory, run `lake env lean --run "$REVIEW/PageBoundControl.lean" "$SOURCE"` using the project's pinned Lean 4.29.1 SDK.

`lib.c` builds a separate AArch64 DSO with large BSS. The source has no PT_PHDR. Its exported verify function checks its own dynamic linker's program table, and in the output also checks the inserted PT_PHDR and cache note. Run in a fresh writable directory. Each Python process below loads one file and calls verify once.

```sh
cc -O2 -fPIC -shared "$REVIEW/lib.c" -Wl,--no-as-needed -Wl,-rpath,"$LIBS" -L"$LIBS" -lfoo -lc -o liboriginal.so
"$CANDIDATE" --build-resolution-cache --output libtarget.so liboriginal.so
LD_LIBRARY_PATH="$LIBS" python3 -c 'import ctypes,os; assert ctypes.CDLL(os.path.abspath("liboriginal.so")).verify(0)==46'
LD_LIBRARY_PATH="$LIBS" python3 -c 'import ctypes,os; assert ctypes.CDLL(os.path.abspath("libtarget.so")).verify(1)==46'
```

Two exploratory changes that removed or reordered PT_PHDR in the *executable* caused the input itself to terminate with SIGSEGV. Only the DSO above supports the positive absent-PHDR result. The x86-64 guest evidence separately replays the long add-rpath operation on the exact intermediate of upstream header-load-pht-growth; this compares the original host-specific regression with the same writer binary. The recorded guest operation makes no claim about executing a cache-bearing x86-64 output. Supply the recorded L2 intermediate (SHA-256 in guest-observation.json), its x86-64 guest sysroot and the QEMU user-mode binary.

```sh
python3 guest.py --candidate "$CANDIDATE" --source "$X86_L2" --emulator "$QEMU" --sysroot "$X86_SYSROOT" --report-dir "$RESULTS"
```

The initial export of the native replay reused the command-line argument name for a subprocess argument list and stopped before reporting results. The corrected script was run from a clean extraction with explicit inputs. The recorded native, DSO and guest receipts identify the exercised files and operations.
