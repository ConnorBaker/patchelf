# Ordered field writes in a successful ADD

The ordinary 1f7b21e5 editor prepends one NEEDED entry. The free and occupied 71,420-byte MIPS inputs differ at file byte 2,008. Both refuse with the same missing-spare diagnostic and preserve a sentinel destination. Clearing only the eight-byte second terminator candidate at 772 (an original dormant NEEDED of 205) makes both commands accept. The requested library appears at pool index 218. The free output is 71,420 bytes and the occupied output is 136,956 bytes.

| DYNAMIC value | Original row and value-field offset | Copied value | Output row and value-field offset | Final value |
| --- | --- | ---: | --- | ---: |
| DT_STRTAB | 10, 624 | 4,195,376 | 11, 632 | 4,196,312 |
| DT_STRSZ | 12, 640 | 218 | 13, 648 | 249 |

The replay reads both original and final coordinates from PT_DYNAMIC. The selected implementation determines the intermediate values: `insertDynamicString` copies original row i to destination i+1 in increasing order using **input** as its read source, then updates relocated STRTAB and STRSZ. Reading from the changing destination would repeatedly copy the first row. Demanding that all individual assignments hold simultaneously in the final file would reject both observed successes. A chronological composition of writes must preserve their errors too. Collecting unchecked edits until after geometry checks can change the first diagnostic. These four normal command checks measure file observations; they exercise no new guest/provider test.

The nine-line `reachedCopySize` theorem establishes a smaller scope: the copy of any prepended row preserves the buffer size given the actual spare-row arithmetic, in-file table extent and same-size staged buffer. The allocator checks a SHT_DYNAMIC owner and excludes prepend for replacePath and replaceSoname. Its remaining prepend branch requires the second terminator. These explain the hypotheses. The theorem does not derive staging size or reachability from the entire setter. A specialized MIPS replacing path branch does no prepend copies at all. The original field-image trial added 85 production lines; this comparison changes zero production lines and retires zero public proof lines.

Supply the matching executable (or its zstd archive) and the Lean 4.29.1 SDK. From this directory run

```sh
python3 replay.py "$PATCHELF_1F7" "$LEAN_SDK"
```

The replay pins the executable digest, takes the original ELF from Git 73ea49ca, rebuilds and kernel-checks the proof with the SDK alone, asserts the four normal outcomes and checks complete SHA-256 digests. Each entry in results.json records the original, the input with the spare row and the corresponding accepted output. All scratch is temporary. The binary's source and build digests are in the [1f7 production receipt](../../../../../../interpreter-path/grouped-mips/whole-1f7b21e5/README.md).
