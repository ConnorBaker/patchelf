# Composed MIPS path requests on the ordinary native editor

In production revision `67896975a823993303f750a1063d51f8bfccc455`, the existing appended-path transaction runs first. A failed transaction can use the versioned MIPS growth placement on the already-composed request. This reaches both ordinary option spellings, ADD and explicit SET of the same joined path. The fallback still requires Linux MIPS32, no interpreter edit, permission to clear obsolete storage and nonempty requested text. It checks physical residual rows/referenced names, mapped roles, initial objects, versions, symbols and relocations on its actual output.

The 24 paired native cases cover free/occupied growth gaps, a dormant full NEEDED alias, a dormant SONAME suffix, a live VERNEED provider alias, both modes and both operations. On the predecessor c6c9, all 12 default-mode commands succeeded and all 12 forced-mode commands refused, preserving the destination sentinel. On 678 all 24 commands reached publication with the requested tag and bytes; every previously successful output was byte-identical. ADD and explicit SET also produced byte-identical files within each source and mode. Every accepted result passed fresh actual role/version/object/relocation readers and retained the post-NULL numeric rows and their four known string values. [Commands and digest-bound outputs](results.json.gz)

With providers explicitly available all 24 fresh guests returned 46. With only the installed executable's search path, the 12 forced RPATH results still returned 46 and the 12 ordinary RUNPATH results returned 127 due to transitive dependency search. The matched command alone does not decide the external dependency environment. The same portable run includes 33 controls for ordinary growth, live version aliases, four supported-placement refusals, and a DSO whose nonempty 32-byte runtime REL table and eventual guest result survive growth.

The source-reverse build compiled 13 modules through Patchelf.Main against 94 unchanged complete source closures on c6c9. Twelve fresh modules generated C identical to their predecessor and reused its exact object. ClassPathSlot generated new C and a new native object. The release binary's SHA-256 is `de69fd0d6db8d2c6da079b6148e3cd8cf9f0260c88e46dda50d69bba8ed40e01`. The [binding ledger](bindings.json.gz) and [independently read compiler graph](verified.json) pin 107 modules, 275 direct imports and 2,022 transitive import hashes. Patchelf.Main reaches 105 project source modules with 29,854 physical and 26,784 nonblank lines, plus two Cli modules. This costs four physical and four nonblank lines over c6c9. These are direct native controls and compiler bindings; a general source-to-success theorem for arbitrary composed-path placement would require further original-file hypotheses.

## Replay

Build c6c9 and 678 with their pinned Lean 4.29.1 and Cli revisions. In the 678 Lake environment create a reader wrapper executing `lake env lean --run /absolute/path/to/Observed.lean "$@"`. The wrapper checks effective path mode and text via the production MIPS roles and calls the existing version, object and relocation readers. The script reconstructs its fixtures from Git and uses a new output directory for each comparison.

```sh
git -C "$REPO" cat-file blob e8bc4c7d761dedf19d5f3b7c509420f2c9062d40 > replay.py
patch -p1 < "$PACKET/comparison.patch"
python3 replay.py --repository "$REPO" --baseline "$C6C9" --editor "$EDITOR" \
  --reader "$READER" --qemu "$QEMU_MIPSEL" --sysroot "$MIPS_SYSROOT" \
  --output "$REPORT" --append
```

The c6c9 baseline native is `7ef52a1713172ca365539b3843a16e7b5135441369f52bb14791913b28ee8d3c`. Its earlier standalone controls and the portable audit of individual source, generated C, object, olean and IR digests are preserved at `858b7c0726433fdf0f3dd315854a863ae78434bc:research/production-cli-parity/foreign-official-mips-pages/residual-consumers/combined-native`. The replay patch applies to the shared source-bound generator at the exact Git blob shown above. Applying the patch freshly reproduced the hash of the executed runner. Both native executables are retained by digest in the verified-native cache.
