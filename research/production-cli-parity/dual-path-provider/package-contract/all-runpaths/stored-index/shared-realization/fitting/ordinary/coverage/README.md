# Ordinary forced RPATH on 42 installed files

Upstream 2b4b49d3 published all 42 edits. Selected 027b published 40; its two refusals preserved existing destination contents. Every published file reopened with exactly one RPATH spelling `$ORIGIN/../lib` and its own original ordered nonpath dynamic string references in all three readers (section-linked, mapped and section-named). The result concerns those reads. The provider experiment below covers one of the outputs more deeply.

| Original storage for the fourteen-byte request | Nix / Conda | Upstream publishes | 027b publishes | Complete native output equality |
|---|---:|---:|---:|---:|
| Same spelling, already RPATH | 0 / 8 | 8 | 8 | 8 identities |
| New spelling fits one original slot | 19 / 1 | 20 | 20 | 20 |
| New spelling exceeds the original singleton | 1 / 11 | 12 | 11 | 0 |
| No original path row | 2 / 0 | 2 | 1 | 0 |

The Nix originals had 20 singleton RUNPATHs (including the empty RUNPATH on libgcc_s) and two absent paths. All 20 Conda originals had a singleton RPATH. The eight Conda identities already had the requested bytes at a common index in both pools. None of the other 34 had that spelling anywhere in both pools. Of those 34, only 20 were candidates for replacement inside the old slot. Their original spellings ranged from 61 to 982 bytes and both editors kept the file size, pool offset and path index. Conda's libtcl8.6 is a changed original RPATH, so its successful fitting edit needs no retag. The twelve too-short spellings comprised one empty, two eight-byte and nine nine-byte strings. The resulting original length, exact original text, mode, pool location and output index are recorded per file in results.json.

All eleven jointly published longer-spelling cases plus pathless Nix libc produced different byte layouts across the two editors despite agreement on the reopened path and ordered retained names. Selected refused the pathless Nix interpreter and Conda libzstd.so.1.5.7 (old RPATH `$ORIGIN/`, eight bytes). Both diagnostics were `patchelf: short spelling requires bounded supported consumers`. Upstream published valid requested readings in those two controls. The diagnostic does not identify the first writer that failed. A zero-length existing RUNPATH and an absent path were kept distinct in the inventory.

## Source-qualified fitting versus observed fitting

The actual 027b source selectors `CanonicalFitting.select {forceRpath := true}` and `PackageRpath.Fitting.Ingress.acquire src request true` each admitted 10 of the 20 physically fitting edits. Every candidate returned by ingress matched the complete published native file. Eight further fits (nix and seven libnix DSOs) reported `not canonical exclusive slot`; two (libstdc++ and libcurl from Nix) reported `VERDEF outside source profile`. Both natives published all ten. For all 20 fits, independently replacing the original tag with RPATH and overwriting just the old slot with the request, NUL and residual X bytes reproduced both complete native files. Thus ten further native outputs use the same observable byte schedule even though these particular original-resource checks decline them. This finite equality does not identify the branch taken by the native process.

Neither source selector admitted an identity, an undersized slot, or a pathless source. Across all 42, canonical decisions were 10 eligible, 8 unchanged spelling, 8 nonexclusive slot, 11 VERDEF outside profile, and 5 not fitting. Ingress substituted its earlier linked-role identity diagnostic for the eight unchanged spellings, with the same accepted originals. The complete decisions and candidate hashes are in admission.json. The underlying 149 source/facet bindings and bound dependency digests were checked against the [eligibility packet](../eligibility/receipt.json). The VM imported that already-verified graph without rebuilding it. Ingress certifies an equality at the storedMode? fitting stage. Its success is independent of the separate measured fact that publication produced each of those ten candidate buffers.

## A moved real DSO needs an additional spelling location

Conda libssl.so.3 originally has RPATH `$ORIGIN/.`, nine bytes. Its direct dependency libcrypto.so.3 is an installed sibling. Move the SSL library under `moved/plugins`, put libcrypto under `moved/lib`, and provide a second physical copy of that same libcrypto through `LD_LIBRARY_PATH`. A fresh Python process loads the SSL library and calls its real TLS_method. The original selects the competing file. After either ordinary operation the same call selects the private file. Withdrawing only the private copy makes the call select the competitor again. Each choice was observed from the actual loaded file in /proc/self/maps. The absolute loader and system C library stayed available throughout.

Both outputs retain the original ordered dependency names. The linked and mapped path index changes from 25268 to 25614 in each. Upstream moves the pool from file offset 45120 to 1452992 and enlarges the file by 87729 bytes. The 027b output places it at 1442184 and adds 79224 bytes. The user-visible requirement is to select the deployed provider in the presence of a competitor. Its satisfaction on these two different layouts demonstrates why extending only an original-slot proof would miss a real relocation. Neither the exact new index nor the amount of growth is a general requirement for this request.

Source SHA-256 is `e5f394252141779dba78faa3a868e0351995aa9647b15fdba93b25e456ea9934`. Upstream output is `cb2af7337b88ea2cec4d6ccd0888a4942192451077ead2b8cec1df0e0e9d8d25`, and selected output is `4bf1fe0d88f231e5830feb24f12b5b564d1fc578310d9d3e4f753bfa36223631`. The competing and private provider copies have identical source bytes. This test distinguishes installed file identity and search precedence, without claiming behavior differences between the copied providers.

## Reproduce

Sources, verified installed hashes, selection rules and excluded aliases come from the [fixed corpus](../../../../ordinary-comparison/corpus/README.md). Each normal editor receives the literal arguments `--force-rpath --set-rpath '$ORIGIN/../lib' --output DESTINATION SOURCE`. The output destination starts with a sentinel, the source hash is checked after both invocations, and all scratch is temporary. check.py accepts the selected executable or its zstd archive and verifies both native executable digests.

```sh
python3 -B check.py "$SELECTED_027B" "$UPSTREAM_2B4B" | cmp - results.json
```


To repeat the optional compiler-interface comparison, use the verified FitSourceIngress upper and matching product lower specified by the eligibility packet. The script authenticates the modules before reading the originals.

```sh
LEAN_PATH="$FIT_SOURCE_UPPER:$PRODUCT_LOWER" python3 -B admission.py "$SDK_BIN" | cmp - admission.json
```
