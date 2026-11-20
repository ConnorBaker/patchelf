# Independent live NEEDED-index replay

Actual normal byte-argv `--replace-needed xx/aaa xx/bbb` was independently executed using old41834d6 and corrected06844895 binaries, on the SAME existing i386 source1f9ef037. Both filename aliases resolve to the same provider inode/hashd59eb33f. The actual R_386_RELATIVE site is the DYNAMIC dependency index word, not its string bytes.

| File | Guest result | File SHA256 |
| --- | ---: | --- |
| Source | 9 | 1f9ef0379305863ec5b27b9cbba50f077782bbbc0d362e67dd855ca2fa36ee09 |
| Actual old CLI output | 2 | 879602210a76b5ac4ba73092c62b41ed29841fbdfcb316684715e9760602675e |
| Actual corrected CLI output | 9 | b1e44d9e53b47884520f619596e7a782ee1b6ecd0fd8ac1fd3055869e253576c |

All three source/target readelf commands exit0. The source hash is unchanged, as is the elected REL row/site; old replacement changes its implicit operand9→2 while the corrected output retains9. This is an actual admitted normal-command discrimination, not merely an allocating-profile refusal. It does not establish arbitrary relocation/loader/ABI correctness. No cold production build, independent ELF writer, or new fixture bytes were made by this reviewer.

[Report](report.json) binds exact binary/source/provider hashes, byte-valued argv, guest loader invocation, class-specific decoded fields and all command exits. Names here are ASCII; invalid-UTF8 argv is not covered. [Portable source generator/replay](../fitting/replay.py) belongs to the implementation owner. `receipts.json.gz` preserves the independent execution source and commands; its private paths are historical provenance, not portable defaults.

The first attempt used a working directory lacking the dependency aliases; all three guests exited127 for missing libraries. Its assertion and repeated diagnostic receipt are retained under `failed-context`, without claiming preservation failure. The corrected run creates private symlinks to the SAME actual provider, executes from that directory, and obtains9→2→9. The first inline attempt had not written its aggregate report before the assertion; the repeated missing-provider diagnostic is explicitly identified, not represented as an original aggregate receipt. No input was overwritten.
