# ELF string-table boundaries and NoName

This isolated successor to `744d274a` fixes two actual `parse`/`validateBytes` classifications. An empty STRTAB with zero symbol-name indices is accepted. A nonempty STRTAB whose first byte is nonzero is rejected, alongside the already rejected missing final NUL. This follows [gABI §4](https://gabi.xinuos.com/elf/04-strtab.html) and the [zero `st_name` semantics in §5.1](https://gabi.xinuos.com/elf/05-symtab.html).

`ElfFile.strtabsWellFormed`, consumed by actual `ElfFile.IsValid` and the parser, now checks `StringTable.AbiWellFormed`: the existing termination invariant plus an initial NUL when nonempty. `dynsymNamesInBounds` and its decision procedure permit name index zero independently of table size; other indices retain their old bound. `Parser.lean` needs no source change. Its existing malformed-table branch consumes the stronger predicate, and an initial-byte violation reports `strtabMalformed`.

The older `StringTable.WellFormed` remains a **termination-only compositional invariant**, not full ABI validity. Its unconditional `append_wellFormed` is true at that weaker strength: appending nonempty text to an empty table does not create an initial NUL. Strengthening that invariant silently would invalidate the theorem or require changing append computation/domain. This patch makes neither change. The actual native validity predicate is strengthened instead. Independent per-owner pool validation must retain this ABI check when composing the separate optional-pool refactor.

The affected actual parser cone has 13 project modules: three freshly strict-compiled (`ElfFile`, unchanged-source `Parser`, unchanged-source `Validate`) and ten whole-source-identical retained prerequisites from the frozen 744d product. Seven generated object controls pass. The original `0-0.o` changes from refusal to acceptance; `nonzero-first.o` changes from acceptance to refusal. Zero/nonzero empty-name distinctions, out-of-bounds nonzero indices, bad initial shstrtab byte and missing final NUL are checked. Fixture bytes reproduce the root controls exactly. `true`, `apt`, and `bluetooth-sendto` still parse/validate; actual `/example` outputs from the unchanged frozen 744d editor on `true`/`apt` also validate. These are output compatibility controls, not a newly rebuilt editor.

**The full downstream build is pending the coordinated join.** A source-import scan identifies 40 potentially affected modules among 102 production modules. One `LayoutEngine` preservation proof contains an explicit predicate lambda; its one-expression adapter is included but has not been compiled here. No full native/editor/research rebuild or suite is claimed. The patch changes nine net production physical lines; exact per-file source counts/hashes are in `receipt.json`. Proof/API consequences of strengthened `strtabs_wf` and relaxed zero-name `dynsym_wf` must be checked in that join. Other inherited validity gaps, including pool ownership/missing-pool treatment and static raw SYMTAB interpretation, are not certified by this patch.

The decision procedure adds a constant-time first-byte check in the existing STRTAB pass, and a zero-index branch in the existing symbol pass. It introduces no additional scan or byte copy. No throughput improvement or measured native performance equivalence is claimed.

For a bounded clean replay, use the pinned 4.29.1 SDK and the immutable built 744d `repo/lean` directory:

```sh
python3 replay.py --sdk "$SDK" --parent "$PARENT_744D/lean" --out "$NEW_DIRECTORY"
```

The runner builds only the actual three-module reverse dependency slice, records fresh pre-compilation import facets, regenerates all seven fixtures and runs the actual parser/validator. Retained sources and artifacts come from the established 744d parent. The earlier manual narrow run used the same isolated ordered closure; portable replay captures the final binding records. No environment dump or private path is required. The preserved `controls.log` additionally records the traditional-input/output controls.
