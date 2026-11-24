# REMOVE from the original file

Apply `register.patch` to 5738d9a6cb3bf873fc59cf5767314215174d5d77. Its five proof-package changes leave the ordinary native SHA-256 at `56b4093d5941148241577a3866d540587e1a3b84fde3d9b2843ab823050a3407`. The new public entry is

```lean
PathRemoval.fromOriginal (src : ByteArray) : Option {p : PathRemoval.Plan src // PathRemoval.Published p}
```

The returned plan gives the changed DYNAMIC bytes and their file offset. It proves the ordinary REMOVE selects those emitted bytes, the final named path is absent, and the original named string-pool window is unchanged. Its file law covers the in-place text argv for bare and flagged REMOVE. The residual premises are a non-option filename, successful source header and original named-path readings, a quiet environment, and a file read yielding those original bytes. The result is the actual write and its public success/error continuation in that post-read world. Source reads which fail are covered by the one-file action before this source-success specialization applies. The original qualifier and its independently varying resource and exclusion cases are described in the [source study](../README.md).

| Whole cost in physical lines | Existing 33 | 34, extend existing proof parameter | 34, general parsed action |
|---|---:|---:|---:|
| Ordinary executable Lean | 4,126 | 4,126 | 4,136 |
| Additional product Lean used by proofs | 646 | 646 | 646 |
| Proof clients | 2,305 | 2,428 | 2,432 |
| All three | 7,077 | **7,200** | **7,214** |
| C++ + Lake + proof-package support | 120 + 18 + 119 | 120 + 18 + 120 | 120 + 18 + 120 |
| With build and proof-package support | 7,334 | **7,458** | **7,472** |

The registered extension uses 88 lines for original geometry and 35 for the file contract. The additional audit import costs one support line. Both new module names and the root fit on existing registry lines. The direct verifier (94 lines), ordinary toolchain/manifest pins (6) and any release receipt are separately attributable distribution costs. No new verifier is needed for adoption. The research comparators and test drivers in this directory are outside those counts.

## One general parsed action

Apply `parsed.patch` after `register.patch` to build the alternative. `CommandLaw.parsedAt` continues from the actual successful parser exit and its returned IO world. It admits raw pathnames, effectful maps, explicit outputs, printing, and multiple input files. `oneFile` identifies the existing text/in-place file action when the parsed command has no explicit output, debug flag or early-print suppression. `single` specializes the ordinary pure parser result for the existing text clients; an environment-provided debug value still reaches the actual action. Earlier text-file clients use this value-preserving specialization for file reading, edit and all write outcomes. The original `lastFile` theorem is preserved. A stronger claim that every final plain filename completes parsing successfully fails because the parser validates mode combinations when argv is exhausted. Historical callers of the former auxiliary `singleCommand`, `singleMode` and `fileAction` would need adapters or migration on this alternative.

Eleven paired invocations checked status, raw stdout/stderr, final file bytes, mode and whether each timestamp changed. GNU-linked `answer()` returned 73 through its private provider on the original, lost the default provider after REMOVE, and returned 73 again with the directory explicitly supplied. The print received the original `libprivate.so\n`. A successfully changed first input stayed published when opening the second failed. A read-only in-place output failed without changing its bytes. A raw map filename and an invalid-UTF-8 input filename were accepted; missing-map diagnosis preceded reading a missing ELF. The alternative native SHA-256 was `f0db86bb1d2fd88698900238261664197ad61c0e36626ad3c855d8c8dbf9b977`.

A further [raw-line rename client](../../../../../../rename-lookup/kept-pool/raw-line/README.md) needs the actual world after parsing its map file. On the general action its complete file proof drops from 89 to 74 lines. The original 82-line stream proof and 19-line literal-row proof remain. Both graphs with that optional client's full 190/175 lines measure 7,390/7,389 Lean, a difference of just one line. The ten earlier file clients plus REMOVE alone favor the proof-only extension by 14 lines. The generalized command therefore has little size justification on the measured consumers.

## Reproduce

Use the pinned Lean SDK and the ordinary proof package's Batteries dependency. From an independent archive of the named commit, apply `register.patch`, run `cd editor && lake build patchelf && ./proofs/check`, and run `source-cases.sh /path/to/editor [/path/to/libpng16.so]`. The latter exercises the new returned subtype on a GNU RUNPATH, RPATH, empty spelling, and optionally installed Nix libpng. It also checks an already filtered input and, with libpng, a cached package outside this certificate. Repeat in a second archive after applying `parsed.patch`. Run `python3 actions.py BASE_BINARY GENERAL_BINARY` as a user whose read-only file cannot be opened for writing. Every changed file and provider probe uses a temporary directory.

`python3 types.py /path/to/editor | sha256sum` gives `780a558bf8767b6e77338e926729355edfe47501ce0efeae2f59701eed25177f` on the original 33 names. The first 33 lines are identical on both enlarged graphs. All 34 lines hash to `7e59edb262a807c2cc9a59e35e1a2096b4f6c8247b26d91371d1849c0cce24b5`. Both passed the stock fresh kernel audit. `raw-client.patch` applies to the materialized RenameFile after the earlier raw-line driver's bounded-input and shared-file patches. Re-elaborate all three files with the respective proof package and run `leanchecker --fresh LiteralRows`. This study compares these two public-source constructions; the wider official package suite is recorded independently at the selected ordinary revision.

### In-place publication and explicit destinations

On 5738d9a6c plus the registered proof, `Predict.lean` produced one expected file from each untouched input before invoking the native editor. On three GNU programs and Nix libpng 1.6.59, the exact in-place bare and flagged commands both changed a sentinel timestamp, emitted empty streams, and produced the predicted bytes. Separate `--output` commands at both flag settings replaced an existing sentinel destination and left the input byte-identical. Each of the 16 files returned the original ordered NEEDED list and an empty printed path. GNU readelf found neither dynamic path tag in any output, including the case whose original tag held an empty string.

Each GNU program initially reached its private provider with an explicit search directory. The two nonempty original paths also reached it without the override. All 12 edited GNU files gave loader status 127 with the private directory absent from the search and returned 73 when it was explicitly supplied. The installed libpng case checks original-to-output bytes and fresh ELF readings. Its prediction covers the 528-byte DYNAMIC at 260112 and retains the 6326-byte named pool at 12936. The cached and repeated-REMOVE negatives still declined the certificate.

Using the audit's own `s!"{root}: {repr info.type}\\n"` concatenation on the 19 original roots followed by the 15 remaining registry entries gives SHA-256 `12fae773f18b7c9e2c7e42b054477da044a19fc281f9e04491daf5ee422c04a2`. All 34 resolved names in that loop are distinct. The per-root digest in the preceding section uses a different serialization.
