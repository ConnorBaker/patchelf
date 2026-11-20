# Actual read-only Nix reference scanner

This nine-line C++ caller invokes the real Nix `scanForReferences`, not a substitute byte scanner. Nix serializes the input as a NAR and searches the supplied candidate references' 32-byte hashes. It opens no store, registers nothing, and changes no input. Output is reference **set membership**, not occurrence count. The Python report separately counts raw hash occurrences. [ELF generators and results](../README.md).

Build against an existing compatible Nix source build. Set `NIX_BUILD` to its Meson build directory containing `compile_commands.json` and `src/lib{store,util}/libnix*.so`. Locate this from your Nix source checkout (`find "$NIX_SOURCE" -name compile_commands.json`); it need not be this author's checkout. Select a C++23 compiler wrapper capable of compiling that checkout and its Boost include directory. The checkout's `compile_commands.json`, `meson-info/intro-dependencies.json` and `meson-uninstalled/nix-store-uninstalled.pc` identify the original compiler dependencies. Installed Nix development outputs can be located using their `lib/pkgconfig/nix-store.pc` and `include/nix/store/path-references.hh`. No particular `/nix/store` path below is a required dependency.

```sh
python3 build.py --nix-build "$NIX_BUILD" --cxx "$CXX" \
  --boost-include "$BOOST_INCLUDE" --out "$FRESH_BUILD"
python3 replay.py --scanner "$FRESH_BUILD/scan" --inputs "$ELF_DIRECTORY" \
  --out "$FRESH_REPORT" --reference "$OLD_STORE_PATH"
```

`scan FILE STORE_BASENAME [STORE_BASENAME...]` prints a line per matched candidate. `replay.py` accepts full store paths, converts to basenames, and allows repeated `--reference` for old/new dependencies. It requires a fresh report directory. Generate the six ELF scenarios using the parent `replay.py`, supplying this scanner as that script's scanner argument, or scan an already generated directory. The fixed SHA examples in the parent receipt depend on the installed Nix path chosen as source text.

The five fresh controls verify: full path found; bare hash without store prefix found; one-character valid-base32 corruption absent; invalid-base32 `e` corruption absent; a hash near 64KiB found. The latter does not assert the library's exact streaming chunk boundary.

The 28 supplied ELF files reproduced the parent's memberships: all originals and all candidates retain the old reference. Baseline and upstream remove it only on disjoint. Their independent-copy outputs contain one hash versus candidate's two, with the same reference set. Disjoint/suffix/last31 witnesses remove the reference; independent witness correctly retains its other occurrence. Both clean compiled harnesses produced identical classifications and independent counts. [First report](first-report.json.gz) · [clean report](clean-report.json.gz).

The recorded run links the actual existing local Nix2.36 shared libraries, Git source57b162a11bcf13902ab58d3303a0bfe0ac192b06. It is not the installed static Nix CLI, a new full Nix build, or proof of the local libraries' complete source ancestry. [Source/library/binary pins](provenance.json.gz) · [exact successful argv and preserved compiler failures](build-attempts.json.gz). The GCC15 wrapper was needed for current C++23 headers and compatible assembler/runtime; earlier system compiler, bare compiler and wrong-host assembler failures are retained. The final portable builder was separately rebuilt and rerun before commit. No ELF execution or native ELF correctness follows from reference scanning.
