# Recovering a parsed ELF from the observations of the encoder

The original source is Git revision `b61dc956`. The comparison is the single-file revision `675e4abd0dd5cbd4e9f9af835e59eade574550ca`, based directly on b61. The runtime encoder, parser, command selection and source preconditions have identical source. Their existing selected-file byte observer continues to be the [ordered encoder fold](../README.md).

`ElfFile.SameSectionReads` in `LayoutEngine.lean` already expects the name and decoded content of every ordinal to agree. The parser is precisely where that content must be derived. `decodeTableRow` gives the dynamic entry at each elected offset of the encoded bytes. The new `dynamicLoopOfRows` applies that observation to the actual terminating decoder. Lean core's `Array.push_extract_getElem` advances the recovered prefix. This one induction handles both the standalone dynamic table and its window inside the encoded file. The latter formerly passed through congruence with a second decoder on a separately serialized table. Raw and string-table sections now both use the established payload extraction directly. Typed section dispatch uses the real decoded constructor and decidable closed section tags.

`sectionsOfReads` uses the actual header projection `toShdr` to reconstruct each section from its decoded content. Both public roundtrip theorems use the same four observed decodes and the same final validity step. The coordinate records written inline in two witness fields were definitionally the existing `toShdr`. All 64 public theorem headers remain identical after whitespace normalization. The old normalized-operation caller, `encode_roundtrip_via_normalized` in `OpAdapterPreservation.lean`, retains its source validity, encoding preconditions and idempotence premises.

| Measured source | b61 | 675e | Change |
|---|---:|---:|---:|
| ByteRoundtrip physical | 2,448 | 1,988 | −460 |
| ByteRoundtrip nonblank | 2,289 | 1,841 | −448 |
| ByteRoundtrip nonblank with comments removed | 1,696 | 1,374 | −322 |
| Full roundtrip proof, 25 project modules and 65 direct project imports | 15,199 | 14,739 | −460 |
| All 159 tracked Lean files under `lean/`, including tests and the lakefile | 36,970 | 36,510 | −460 |

The separate replay packet adds a 39-line Lean test driver. Charging those controls with the product leaves a net reduction of 421 Lean lines. It adds no proof adapters to the product or its callers.

The roundtrip remains conditional. A raw NULL entry containing 99 can disclose byte 34 of the previous backing because the encoder skips that section. A NOBITS section with memory extent 17 can reopen even beyond file EOF. An overlong raw payload is rejected as a whole by the capacity-preserving writer, whereas reading the same range can return a clipped nonempty suffix. Two valid overlapping writes take their last bytes in order. Dynamic decoding returns early on the first DT_NULL. An empty table remains empty. These distinctions preclude a general assertion that every declared row or every declared window reopens to its requested value. [Controls](Sections.lean) and [earlier overlap tests](../Observe.lean).

Run `python3 replay.py REPO SDK_BIN` with the pinned Lean 4.29.1 tools. The replay builds one small coherent project graph on fresh private facets, compiles both proof endpoints, checks the kernel and the literal normalized-operation theorem, and runs both controls on upstream's checked-in amd64 file. It does not mix facets from native Lake and direct Lean builds. The separately completed strict check on the 24 native dependency modules used the exact source and artifact hashes from the b61 normal Lake ledger.

Both source revisions passed kernel checks of the complete module and the extracted caller. On each revision all 21 ordered-write controls and the 10 controls above passed. The proof module's generated IR was byte-identical, 13,920 bytes, SHA-256 `6463000a1cce759a20768c0a49e451c16a4211015f9482f53ba317438e779f56`. The normal Main does not import this library proof module. This measures source maintenance of the public proof, with no claimed reduction in command execution cost. [Outputs](controls.log)
