# When an extension may replace zero fill with a file mapping

For an enrolled object span whose original last readable LOAD supplies zero fill throughout, the initial payload is its length and `none`. Suppose the candidate exits that zero-fill branch, elects one file origin for the span through its ordered LOADs, and the whole slice lies in the candidate file. **The same payload is returned if and only if every byte of that file slice is zero.** A one-byte observation is the length-one specialization. This supplies a feasibility criterion for a proposed placement using its LOAD geometry and known file contents. The hypotheses permit the physical origin and the LOAD list to change. The ABI defines the part of a PT_LOAD memory image beyond `p_filesz` as zero-initialized. [System V gABI §7.2, PT_LOAD](https://gabi.xinuos.com/elf/07-pheader.html#segment-types)

`fromZeroFill` and `toFile_iff` establish the two sides on the actual 027b `ClassView.objectPayload`. Rewriting the original observation by the former gives exactly the latter’s equivalence, with the actual original reader on the right of the equality. Both views and their role-specific LOAD lists are independent. The new origin and bounds derive the successful `View.runtimeOrigin` and `View.runtimeBytes`; no successful new payload check is assumed. The proof uses core `Array.all_eq_true_iff_forall_mem`. The existing `VersionSupport.objectPayload_eq` assumes one fixed list of LOAD layers across a byte edit. Its premise does not compare the different page elections in this case. The 24-line proof imports ClassObjects alone (8 existing modules, 2,628 physical lines, 7 internal dependency edges). The separate controls additionally import the actual MappedPathSet caller. [Prior frame proof](../../../../../../../../../../path-version-needs/object-source/ObjectPayloadSupport.lean)

The two actual dynamic STT_OBJECTs occupy four bytes each at VAs 0x11006c and 0x110070. Each of the two roles at each registered page size (4, 8, 16, 32, 64 KiB) independently elects their runtime declarations. The controls re-elect these in six fresh files, then compare the entire `MappedPathSet.initialObjectsAt` result with the original.

| File | Initial payloads at those VAs | Complete original object observation |
| --- | --- | --- |
| Installed Conda source | Zero-fill, both zero | Equal |
| Ordinary extension | File offsets 0x10006c and 0x100070, bytes `20 28 63 6f` and `6e 64 61 2d` | Different |
| Separate read-only pool placement | Zero-fill, both zero | Equal |
| Upstream C++ output | Zero-fill, both zero | Different table identifiers elsewhere |
| Original with final RW file size extended to its memory size and eight physical bytes cleared | File-backed, both zero | Equal |
| Ordinary extension with only the same eight physical bytes cleared | File-backed, both zero | Equal |

For the proposed ordinary extension, those eight physical bytes already spell ` (conda-` in the original file. The candidate retains them byte for byte. Thus original file contents and that specific placement’s VA-to-file election predict the conflict before publication.

On the last row the normal forced-SET `MappedPathSet.check` also returns the complete supplied bytes, as it does for the separate read-only placement. It rejects the untouched extension with `initial object data changed`. The eight cleared bytes belong to the nonallocated `.comment` file payload. That mutation shows this particular observer can accept changing backing or changing section contents. It does not establish that clearing those bytes is a generally authorized transformation. Conversely, the synthetic file-backed original and the unmodified ordinary candidate give the same two physical offsets and different values. Origin equality alone cannot establish retention.

The iff concerns the elected initial byte contents before relocation. It applies on affine, wholly file-backed new windows and the specified original zero-fill election. Object enrollment, page registration, publication, unrelated role meanings, and any further loader effects remain separate. Existing native execution and the controls on the exact ordinary writer are in the [parent evidence](../README.md). The read-only pool candidate comes from the [placement comparison](../../pool-choice/).

Run `python3 replay.py SDK_BIN PRODUCT_LIB ORIGINAL ORDINARY_CANDIDATE GOOD_RO CPP_OUTPUT` using Lean 4.29.1 and the 027b parent tier. The script verifies all 40 product modules used by the controls against the parent's source and facet ledger, checks the four input and two derived SHA-256 digests, fresh-compiles the proof, runs the kernel checker and replays all six cases. [Exact output](controls.log)

Root independently kernel-checked the proof and ran the six-image controls with the same results.
