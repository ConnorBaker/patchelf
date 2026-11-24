# Named path selection on an ordinary GNU package

The strict reader rejected a valid request for the existing RUNPATH. The DSO has a section-linked string table used by the loader and a second table elected by the name `.dynstr`. They occupy different file offsets. Both spell the requested path and the original library returns 17. Upstream and the selected 5fa editor return success and copy the exact source to the explicit output. The strict Lean reader instead returns 1, reports `named path owners differ` and leaves the destination sentinel intact. It does this for bare SET, early print, `--no-clobber-old-sections`, and print plus that flag. Its entire maintained suite had passed. [GNU fixture](../matrix.py) · [Strict gate](v3.json.gz)

The 3887ff72 candidate admits all four identities. Its dedicated SET qualifies the dynamic owner, runs the existing edit, and reads the independently named path from the resulting bytes. Keep-old checks original storage when an edit changes it. The adjacent controls vary the tag and the old values separately. [Corrected gate](joined.json.gz)

| Source and SET for the runtime spelling | Upstream | 5fa | Strict 46f1c62a | Combined 3887ff72 |
| --- | --- | --- | --- | --- |
| Two tables spell the same value | Exact identity | Exact identity | Refuses | Exact identity |
| Same tables, forced RPATH | Tag 29 becomes 15 | Tag 29 becomes 15 | Refuses | Tag 29 becomes 15 |
| Named table starts with a different value | Changes named spelling | Leaves the stale named spelling | Refuses | Refuses, destination intact |

The maintained allocated-table cases independently vary bytes at the proposed string index. On the matching source, the final named read and package resolve to the requested path and provider 47. Changing the first byte only in the separately named pool makes the candidate refuse. On a shorter request upstream prints the new value while the package still returns 17. Other cases exercise named and runtime old values that differ, a memory-only named section, and in-place keep-old identity with unchanged modification time. On each accepted test operation, the suite compares bare output bytes with early-print output bytes. [Suite source and digests](joined.json.gz)

| Executed checks | Strict 46f1c62a | Combined 3887ff72 |
| --- | ---: | ---: |
| Maintained ordinary command invocations | 629 | 646 |
| Independently compiled C++ invocations in the maintained suite | 395 | 415 |
| Guest processes / readelf calls / Nix NAR scans | 98 / 236 / 10 | 98 / 236 / 10 |
| Upstream Automake pass / fail / skip | 63 / 2 / 10 | 63 / 2 / 10 |
| Seeded paired property invocations matching the 5fa baseline | 147 | 147 |

Upstream C++ has 65 passes, 0 failures and 10 skips on the same 75 entries. Both Lean candidates and 5fa fail `invalid-elf.sh` and `shared-rpath.sh`. The installed tests ran modified Nix hello and Conda zstd with both short and long interpreter names, compared NAR references and tested a loaded Conda zstd library. Unmodified auditwheel 6.8.2 repaired a local wheel using either candidate. The moved installation imported its renamed provider and returned 73. Removing that provider prevented import. The older pre-version Lean command failed auditwheel's version gate. [Stock and installed replay](../../../raw-provider/component-split/whole-suite/README.md) · [Wheel repair and withdrawal](../../../version-interface/replay.py)

Both receipts include source and test digests, native SHA-256, per-script stock statuses, the property seed, installed results, the complete named-reader matrix and stdout, stderr, destination and package results for each identity. The pinned Lean 4.36.0-rc2 builds started with empty Lake directories. Each ran `editor/proofs/check`, including `leanchecker --fresh Audit`. The strict editor retained 24 registered roots and the supplemental `Named` module was separately fresh-checked. The combined editor checked 25 roots including `Fit.qualify`. The fitting theorem has its own source domain. The test matrix varies owners beyond that domain. [Strict proof and matrix](v3.json.gz) · [Combined proof and matrix](joined.json.gz)

For the strict graph, apply the [v3 patch](../candidate.patch) and [direct flags proof patch](../../../package-options/projected-flags/direct.patch) with `patch --fuzz=0 -p1` at the root of 5fa144a4a. The combined source is `c026bb9beaef4ada1902acd3f743286c40c50252`. Its maintained test additionally rereads the linked string-table index independently of the upstream named path and running provider. On each exact graph build `lake build patchelf` in `editor`, then run `./proofs/check`. Run the two matrix modes from the named-path directory with the reference and both binaries supplied as filesystem paths.

```sh
python3 -B matrix.py "$editor" "$cpp" matrix.json baseline="$previous" integrated="$native"
python3 -B matrix.py "$editor" "$cpp" identity.json baseline="$previous" integrated="$native" --identity
```

For the full gate, also run the stock, installed and auditwheel checks linked above. Run the maintained wrapper against the tests from the source being measured. Configured C++ and the C++ binary compiled by the maintained Python entry use distinct build commands and have separate hashes in each receipt.
