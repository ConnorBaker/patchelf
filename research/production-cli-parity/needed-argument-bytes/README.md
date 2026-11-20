# Literal dependency names in the upstream flag interface

POSIX argv supplies the two operands of `--replace-needed` as byte strings. Pinned upstream takes each operand directly, including an initial @. Each source occurrence consults the final mapping for its original bytes once. The ELF observations include ordered DT_NEEDED names and GNU version filenames through each file’s runtime and section-linked string tables. [Upstream dispatch](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L3205-L3210) · [Byte-valued flag parser](../../../lean/Patchelf/CLI/FlagArgs.lean) · [Request, stored and allocating implementations](../../../lean/Patchelf/Elf/NeededReplacement.lean).

On production source `1fc174237ddfb3333e5d37b916af3cd522b6434b` both operands share the existing raw-argv accessor with path edits. Ordinary UTF-8 uses its direct encoding. A string containing U+FFFD consults the corresponding original argv index. Deduplication and suffix checks use bytes. The allocating fallback also keys its pool by bytes and appends through the existing terminated string constructor. The production change costs three net physical Lean lines against joint parent `5318f52`. The flag-map suite adds 28 net test lines.

| Source/operation | Upstream C and successor | Joint parent |
|---|---|---|
| Distinct dependencies 40FF and 40EFBFBD, rename only 40FF to new raw text | Each runtime and section view selects the intended provider; native call succeeds | Selects the other name; native binding fails |
| Only 40EFBFBD exists, request 40FF | Both dependencies retained; native call succeeds | Replaces genuine UTF-8 dependency |
| Invalid 40FF and 40FE, repeated key and simultaneous cycle | Last physical option for each key wins; native call succeeds | Fails to apply the requested swap |
| Same two invalid keys, each replaced by its one-byte suffix | Both views select the requested byte; native call succeeds | Keeps the old names |
| Version filename and auxiliary hash share a word, both keys renamed to suffixes | C changes the retained hash from 89 to 127. Successor refuses and preserves the destination sentinel | Leaves names and hash unchanged |
| AArch64 true with first byte of libc.so.6 changed to FF, replace by ordinary libc.so.6 | Fresh output runs with exit 0 | Reports success but the output still requires FFibc.so.6 and exits 127 |

The four provider cases execute a real linked caller with immediate binding and matching versioned DSOs on the host glibc. The alias case checks source and emitted bytes without native execution. Literal byte pairs, all four independently read name lists, provider executions, sentinel states and binary hashes appear in [results](results.json). The checked-in [normal interface test](../../../lean/tests/test-flag-maps.sh) uses the same compiler-generated fixture. All twenty prior normalized cases, full-suite and whole-port acceptance carry their own source pins.

`byte_request_stored` proves that the actual request constructor and its ordinary apply function succeed on the selected runtime profile when source interpretation succeeds, the requested meaning changes, and the stored resources admit the byte pairs. It preserves the original GNU auxiliary requirements while computing all requested dual-view names. The theorem quantifies over the supplied parsed ELF value, with its actual runtime-presence selector as a premise. Native argv ingress, cache publication, file IO, newly allocating layouts and legacy subcommand parsing have distinct contracts. On Lean 4.29.1 the theorem passes warnings-as-errors and the ordinary 200,000 heartbeat budget, using propext, Classical.choice and Quot.sound. [Proof](SourceRequest.lean).

Reproduce all three executable comparisons with the exact binary hashes listed in results. Point `--repo` at a repository containing the tested source commit. The ELF64 little-endian Linux host needs a native C toolchain, a glibc loader, and Python 3. The recorded installed executable was AArch64 true.

```sh
python3 replay.py --upstream "$CPP" --parent "$JOINT5318" --candidate "$RAW1FC" \
    --true /usr/bin/true --repo "$REPO" --out results-local.json
(cd "$REPO/lean" && lake env lean -DwarningAsError=true -DmaxHeartbeats=200000 \
    ../research/production-cli-parity/needed-argument-bytes/SourceRequest.lean)
```
