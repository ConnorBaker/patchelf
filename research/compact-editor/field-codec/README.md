# Reading a fixed-width ELF field after writing it

For both a FLAGS_1 operand (four or eight bytes) and a symbol version (two bytes), writing a value `n` between arbitrary byte arrays `pre` and `post` should read back at `pre.size` as `n % 256^width`. A representable value reads back exactly. Truncation should retain the existing error, including a zero-width request whose offset already exceeds EOF. [Selected field code](../../../editor/Editor/Header.lean) · [DYNAMIC source theorem](../../../editor/Editor/DynamicPrefixProof.lean) · [Version-table reader](../../../editor/Editor/SymbolVersion.lean)

I compared the ordinary command and registered proof clients at `343ab7525` with two executable interpretations. The **core** variant folds a bounds-checked byte window and emits exactly the required number of octets by quotient and remainder. Lean’s `Nat.mod_mul` gives the numeric round trip by induction on width. The **direct Mathlib** variant uses `Nat.ofDigits` and `Nat.digitsAppend`, reducing the input modulo field capacity before padding. Reversal gives big-endian order in both. Mathlib supplies both inverses on fixed-length, radix-bounded lists, including padded zero. A separately compiled proof relates the *core candidate* to that bijection and recovers the original octet values after decoding. [Core variant](core.patch) · [Direct variant relative to core](direct.patch) · [Proof-only correspondence](Bridge.lean) · [Core modular law](https://github.com/leanprover/lean4/blob/v4.29.1/src/Init/Data/Nat/Mod.lean#L57-L78) · [Mathlib inverse](https://github.com/leanprover-community/mathlib4/blob/5e932f97dd25535344f80f9dd8da3aab83df0fe6/Mathlib/Data/Nat/Digits/Lemmas.lean#L329-L374)

The FLAGS source theorem consumes a reading of the original tag and a bound on the requested operand. These imply a successful reading of the changed cell for every admitted value. The version theorem reads the selected ordinal directly from the complete encoded table. Both existing single-file argv proofs and the earlier extracted-halfword statement compiled in each variant. The FLAGS proof still needs its directory, access and extent conditions. The halfword law describes the encoded table, and the ordinary writer still rereads the published file. [Caller changes](core.patch) · [Prior halfword statement](KeptWord.lean) · [Actual argv clients](clients.py)

| Physical maintained source | Selected | Core window | Direct Mathlib |
| --- | ---: | ---: | ---: |
| Main and 16 project imports | 3,215 | 3,249 | 3,241 |
| Separate DYNAMIC proof | 352 | 363 | 363 |
| Cache and FLAGS file proofs with original snapshot | 202 | 200 | 200 |
| Prior extracted-halfword proof | 21 | 16 | 16 |
| **Lean total with the retained public obligations** | **3,790** | **3,828** | **3,820** |
| Optional core-to-Mathlib correspondence | | 31 | |
| C adapter | 43 | 43 | 43 |
| Lake configuration | 16 | 16 | 17 |
| Native executable, bytes | 6,745,200 | 6,740,848 | 174,181,904 |

Seven lines retire from the file and halfword proofs. Both candidates add a universal scalar law and strengthen the changed FLAGS source theorem. Overall, core adds 38 Lean lines and direct Mathlib adds 30. The optional correspondence raises the core delta to 69. The direct import also reserves the parser token `to` and makes three existing `simp` proofs close before their trailing `rfl`. The direct patch charges the resulting parser and proof edits. The large direct binary is attributable to the runtime import. The proof-only interpretation keeps the native within 4,352 bytes of the selected editor. Core’s eight-byte UInt64 readers assert exact size. BitVec splitting supplies inverse laws but still needs an ELF byte-window interpretation. [Cost accounting](replay.py) · [UInt64 readers](https://github.com/leanprover/lean4/blob/v4.29.1/src/Init/Data/ByteArray/Extra.lean#L15-L46) · [BitVec extraction](https://github.com/leanprover/lean4/blob/v4.29.1/src/Init/Data/BitVec/Lemmas.lean#L3122-L3127)

**The cost of the universal theorem against the unchanged editor remains open.** The encoder shifts by `8*i` and narrows to UInt8. The decoder indexes the entire file in a bounded range loop with accumulator `v*256 + byte`. A proof-only adapter must identify the shifted byte with its radix digit and the ordered loop accumulator with the value of the extracted window, including the endian-dependent index and its bounds. The FLAG request uses OR to produce the numeric operand. Neither candidate establishes those bridges for the unmodified editor. The 38-line increase measures one construction and supplies no lower bound. [Selected shift and loop](../../../editor/Editor/Header.lean) · [FLAG operation](../../../editor/Editor/Dynamic.lean) · [Actual correspondence proved](Bridge.lean)

All 696 scalar observations matched across the three builds. They cover fixed input bytes and encoded numbers, both byte orders, widths zero through eleven, padding, overflow, unaligned reads and offsets through `2^80`. The ordinary commands made byte-identical changes to Ubuntu AArch64 libc. GNU readelf observed NODEFLIB and the cleared version on `getpid`. The system loader listed the edited libc and executed a shell with it. Initial twelve-round interleaved selected/core/direct medians were 19.47/19.60/37.27 ms for NODEFLIB and 329.08/319.36/348.46 ms for clearing the version. Each sample starts a new process after a warmup with normal filesystem caching. These timings cover two edits on one machine. Upstream suite coverage for these research products remains unmeasured. [Timings and digests](results.json) · [Scalar controls](Cases.lean) · [Independent ABI and loader checks](benchmark.py)

Run with the Lean 4.29.1 SDK on `PATH`, a Mathlib clone with its dependencies in `.lake/packages`, GNU readelf and a dynamically linked Linux shell. The runner checks out pinned sources, fetches the digits dependency closure in a private cache, builds three native commands, elaborates their file proofs, compares scalar cases and tests the package loader. All build trees are temporary. [Runner](replay.py)

```sh
python3 research/compact-editor/field-codec/replay.py --libc /usr/lib/aarch64-linux-gnu/libc.so.6
```

The timed Lake build includes the native CLI and DYNAMIC proof, starting with empty editor build directories. The direct tier starts with the pinned digits dependency’s downloaded Lean interfaces and generated C. Its additional native objects and link are part of the measurement. The separate Mathlib cache fetch, file-client elaboration, optional bridge and benchmark are outside those build intervals. In the initial isolated setup the digits closure contained 1,002 cache entries, acquisition plus cache-tool construction took 19.20 s, and the separate bridge elaborated in 1.46 s with the cached interfaces. [Build procedure](replay.py) · [Pinned Mathlib declarations](https://github.com/leanprover-community/mathlib4/blob/5e932f97dd25535344f80f9dd8da3aab83df0fe6/Mathlib/Data/Nat/Digits/Lemmas.lean#L329-L374)

| Clean replay, selected / core / direct | Selected | Core window | Direct Mathlib |
| --- | ---: | ---: | ---: |
| Cold native and DYNAMIC proof build (s) | 24.11 | 20.02 | 57.49 |
| NODEFLIB process median (ms) | 125.10 | 118.62 | 293.93 |
| Clear getpid process median (ms) | 1042.48 | 1022.00 | 842.98 |

The later replay coincided with other host builds. It reproduced all three native binary digests, all 696 scalar readings and both edited-file digests. Its process timings differ materially from the first run, including a reversal for the direct version edit. These samples establish executable cost on the measured runs and do not establish a general speed ordering. [Both runs and individual samples](results.json)
