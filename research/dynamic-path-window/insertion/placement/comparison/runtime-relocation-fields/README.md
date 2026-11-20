# Actual relocation fields and encoded symbol names

This frozen comparison provides the 20 source modules independently verified in `794143b` (`../relocation-choice-independent`). `RelocationPublic.useful` derives actual `RelocationChoice.set` success from source `Ready`, retains the existing symbol/runpath effect, and preserves ordered `(encoded ordinal, symbol Name)` observations read through each file's actual runtime LOAD mapping. NoName and a nonzero empty name differ. This is a conservative all-encoded-ordinal observation, **not** the necessary loader lookup set or a loader-safety theorem.

The caller supports source DT_RELA and DT_JMPREL/DT_RELA tables; REL, RELR and the listed packed encodings are refused. It follows each encoded ordinal directly from DT_SYMTAB/DT_SYMENT and runtime STRTAB, without using the SHT symbol count as ELF meaning. Ordinary apt fresh insertion and bluetooth stored insertion pass. A shortened selected symbol table with an aliased ordinal-3 empty name refuses fresh insertion; the corresponding safe stored-string choice passes. The independent package records actual outputs, source fixtures, full comparisons and native discriminators.

A counted AArch64 RELATIVE relocation can ignore its encoded ordinal. The frozen observer nevertheless reads that ordinal, so it can reject a source whose native execution is unchanged. A successor specializes the same reader/Plan to explicit value-equation name inputs. Neither equal name inputs nor these observations alone establish equal relocation values: that additionally depends on operation, site, bases, symbol resolution, context and platform addend policy. glibc may also access VERSYM before its architecture-specific RELATIVE operation.

`TypedRuntimeRoles` is the original 171-line runtime plus one explicit import; all non-import lines match. `adaptations.json` pins predecessor and selected source hashes, with reversible source diffs. TypedRows/TypedTable retain the executable codecs; unused historical fixtures and three unused projection proofs are intentionally omitted, with no live-proof retirement credit. The extracted `relocationParts` retains the existing function and qualified name. Source size includes proofs and is not executable size or a concision acceptance.

`sources.json` pins the exact selected 20 sources; `parent-sources.json` binds the committed 170-member strong parent, SDK and mathlib. It is not a claim that one 170-member inventory describes every artifact in the historical 398-member environment. The independent verification records bind the actual used transitive compiler sources/artifacts. No new build or expanded validity claim is made by this source publication.

Reconstruct project sources from Git (no private `/tmp` source dependency):

```sh
python3 reconstruct.py --repo /path/to/patchelf-lean-rebased --out /new/empty/source-directory
```

Then use the pinned SDK/mathlib and the established source-reverse build protocol. The independent sibling contains the actual verifier/replay entry points and compact lossless binding transcripts. This package adds source reconstruction, not an independent new compilation. The complete goal, general removal/rehome caller, full ELF/ABI interpretation and production migration remain open.
