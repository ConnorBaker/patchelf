# An installed Nix executable and libnixstore after RUNPATH edits

Both Lean editors returned success for all eight nonidentity edits and emitted the requested ELF RUNPATH with the original DT_NEEDED list. All eight native clients then died with SIGSEGV before completing the command. Upstream patchelf succeeded on both edits to both files, and the loader initialized the intended original provider through the new origin-relative directory. The unchanged sources worked. All six editors' identity trials (two files, three editors) produced the original bytes and ran successfully. [Exact inputs, requests, client output and loader traces](requests.json.gz)

| Original installed AArch64 file | Adjusted direct provider | GNU version-needs region | Differing bytes in each Lean output |
| --- | --- | ---: | ---: |
| nix-pgo executable from the installed profile wrapper | libnixstore.so.2.36.0 | 448 bytes / four parent records | 154 |
| libnixstore.so.2.36.0 from that executable's direct closure | libseccomp.so.2 | 560 bytes / five parent records | 187 |

For each file, the fitting request replaced its original provider directory with `$ORIGIN/providers`. The growing request prepended that directory to the original path. A local symlink in each test directory pointed to the very same provider file in the store. A fresh process ran the real Nix client offline with the dummy store backend and queried `store info --json`. Library cases used the installed executable with the copied DSO preloaded. Glibc's initialization log identified both libnixstore and libseccomp on successful executions. The returned JSON identified the trusted dummy store. The test reads original installed package files, uses isolated temporary copies, and performs no derivation builds or store writes. [Runner](replay.py) · [Original file, provider and editor digests](requests.json.gz)

## Which bytes caused the failure?

The original VERNEED parent records precede the auxiliary region. A nonfinal parent's `vn_next` is 16. Its `vn_aux` reaches the appropriate auxiliary list farther ahead. Neither value authorizes assuming each parent's auxiliaries are packed immediately after it. Each Lean output keeps the original runtime version table address and region size. Following the actual edges on the rewritten executable reaches an early auxiliary terminator. Following them on the rewritten library reaches a parent whose version is 17124. The library client also reports that an original C++ version is expected from libcurl. The upstream edits preserve this region byte for byte. [Decoded chains, bounds and emitted bytes](interventions.json.gz) · [Independent reader](version.py)

Two in-file interventions isolate the failed observation. Copying back **only the original version-needs region** into each of the eight edited files restored successful execution with the intended provider origin. Copying **only the damaged region** into each corresponding original caused all eight healthy clients to fail. Executable trials died with SIGSEGV and DSO trials exited 127. The edits in 1c9bcc72 already exhibit this behavior, so the c49d2ae8 object-observation change cannot by itself account for its introduction. [Bidirectional interventions](interventions.json.gz)

## Reproduction

Use a native AArch64 Linux installation with these Nix store paths present. The wrapper and both source paths are the ones in the receipt. Upstream is 2b4b49d36b62690860414dd127f567be4f1f3208, with Lean editors 1c9bcc7218a6833051e1fda77a58c8323bbb1dd8 and c49d2ae8d80fc98997c3c8bd7f715349225cf8c5. Supply absolute binary paths and a fresh output directory. Readelf and GNU glibc provide the two independent ELF observations. [Input receipt](requests.json.gz)

```sh
python3 replay.py --wrapper "$wrapper" --nix "$nix_elf" --lib "$libnixstore" \
  --provider "$libseccomp" --old "$lean_1c9" --new "$lean_c49" --cpp "$upstream" --out "$output"
python3 version.py "$output"
```

The version requirements can be preserved under a different table layout. Root rebuilt each requirement followed by its auxiliaries, deriving `vn_aux`, `vn_next` and `vna_next` from their new locations. An independent walk from the emitted PT_DYNAMIC follows those edges and resolves filenames and version names through the emitted DT_STRTAB. Ordered filenames, version format, auxiliary names, hashes, flags and ordinals match the original. The Nix executable's table changes 158 of 448 bytes, and libnixstore's changes 192 of 560. All four fitting/growing outputs execute the real Nix client and reach the requested provider through `$ORIGIN/providers`. Requiring identical source table bytes would exclude these valid realizations. The comparison pins the assumption that each demanded virtual interval has one file-backed LOAD on these fixtures. [Construction, semantic reader and host client](repack.py) · [Four native controls](repacked.json).

On the fitting edits root also ran bba77655's actual `pathNameSource` and `PathOccurrences.check` directly on each original/output pair. Both source acquisitions selected one linked role and two runtime roles at each of 4, 8, 16, 32 and 64 KiB. Both checks returned the supplied broken output. The ordinary checker therefore has a missing retained observation even when every one of those roles is acquired. [Exact Lean probe](Reached.lean) · [Production check and additional acquisition scope](../runtime-path-stop/public-symbol-choice/ordinary-some/counted-direct/README.md)

A second real-package request renames the versioned dependency `libstdc++.so.6` to `relocated-cxx-runtime.so.6`, which resolves to the same installed library through a temporary local symlink. Upstream runs the client in all eight cases across the executable and the DSO: rename alone, both edits in one command, or the two edits in either order. bba77655 handles rename alone on both files. On each file the combined invocation refuses; SET followed by rename refuses at the second command; rename followed by SET publishes a file whose client receives SIGSEGV. These four command forms have different publication boundaries. The library trial uses the installed Nix executable with the edited DSO preloaded, so the loader can already have selected the same C++ runtime. [Commands, requests and reader](compose.py) · [Upstream runs](composition-upstream.json) · [bba77655 runs](composition-bba.json)
