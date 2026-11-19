# New nonempty RUNPATH using the existing runtime string pool

This isolated research operator inserts genuinely new `$ORIGIN/lib` into an untouched installed apt ELF. It reads the actual runtime header, PHT, DYNAMIC and string pool, writes a NUL-terminated string into a qualified pool tail, and replaces the first DYNAMIC terminator with `DT_RUNPATH` plus the new pool index. It keeps the next source terminator. It uses neither `DirectBoundary.readBoundary` nor a future output checker to decide applicability.

`RuntimeNewTextSuccess.useful` proves that independently source-evaluable resources imply actual `set` success and actual emitted runtime decoding: old rows and enriched entries in their original order, followed by the new RUNPATH entry. `RuntimeNewTextCertificate.certified` executes that same `set`, returning its actual Buffer with the interpretation proof. The default CLI consumes this certificate after deciding the source resources. The stronger exact append equation implies the SAME `PathOrderProjection` of the requested Some RUNPATH interpretation; it does not assert equality with the historical specification's concrete prepended position.

## Run

Use the pinned Lean 4.36.0-rc2 SDK and matching mathlib checkout. Build once from the frozen source closure:

```sh
python3 build.py --lake "$LEAN_SDK_LAKE" --mathlib "$MATHLIB_ROOT"
./set-runpath fixtures/apt.elf apt-with-runpath.elf '$ORIGIN/lib'
```

Input and output paths are relative to the calling directory, including paths containing spaces. An established consistent parent can be supplied using `--parent-result` and `--parent-olean`; reuse requires identity of every selected transitive source, rather than immediate artifact equality. The parent result may use the established `sources` catalogue or this builder's own `modules` catalogue, each mapping module names to `source_sha256` and `artifact_sha256`; ambiguous catalogues are rejected. Parent consistency must already be established independently. The build includes all selected owned-declaration axiom audits. The wrapper emits bytes only; file mode changes are outside its pure theorem.

The source fixture SHA256 is `83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01`. The request is absent from its source pool. The actual certificate accepts pool index 1691, physical bytes 3707–3718, with 31 old live DYNAMIC rows. Its emitted SHA256 is `a08d891d9f421b443a55a17d67090169c56a760787b10c40d98a919b69e50886`. The independent real-input packet at `../real-nonempty-path/` links these exact bytes to successful loader selection of a packaged private library and unchanged apt version execution; those are finite native controls.

## Declared observations and restrictions

The theorem retains ordered runtime DYNAMIC entries, including exact classified source strings, duplicates, numeric fields and pool coordinates. It adds present RUNPATH text, including Some-empty when requested. It does not retain arbitrary interior pool references: each elected source CString's actual characters **and first terminal NUL** must be disjoint from the new text write. Nonzero empty-name and suffix references are therefore considered explicitly. An equal terminal-NUL alias is conservatively excluded even when its byte would remain equal; this is a supported subset, not a necessity claim.

Source resources require a pathless runtime source, an in-file pool with enough zero tail bytes, a bounded index, PT_DYNAMIC room for the added row and terminator, a following source NULL row, and numerical separation from the header, PHT, DYNAMIC and relevant pool writes. These are realization and supported-profile restrictions. No LOAD or section is extended, and zero padding alone does not establish ownership. The complete source predicate uses the decoder's actual text-bearing entries, not a fictitious CString at every numeric DYNAMIC value.

The low theorem makes no universal SHT, DYNSYM/hash/version, GOT, debugger, provider, loader or obsolete-path cleanup claim. `../source-retained-newtext/` separately audits elected apt readers and provides stronger source-qualified reader lemmas, including a genuine DYNSYM-name alias rejection. Native success on the ordinary fixture is separate from those kernel theorems. This research route is not a replacement for the production CLI or whole PathEffect.

## Scope and cost

`cost.json` is generated from the exact selected sources. The certificate CLI has 46 project modules / 5931 physical lines; the abstract requested projection has 54 modules / 6607 physical lines. Neither imports DirectBoundary. The 11 newly selected files total 630 physical lines, including generic proofs, the constructive source decision, the certificate, both drivers and projection adapter. No production retirement or equal-contract net savings is claimed. The shared low `RuntimeSlot.realize` is parameterized by an arbitrary source string index. Its range permits existing text and newly written text; the actual new-text operator consumes it. Existing high PoolSlot callers have not migrated to that lemma and retain separate, richer linking observations.

`PathOrderMeaning` contains the existing shared low projection declarations under the same namespace. The optional `projection-compatibility/PathOrderProjection.lean` reexports those declarations and retains the original checked corollary. Historical immutable bundles are untouched. The independent review records the actual affected reverse clients.

`primary/sources/NewTextMain.lean` is the separately counted raw diagnostic caller reused by the retained-reader alias controls; it is not the default certificate caller. Portable source/admission controls run with `python3 tests/replay.py --lake "$LEAN_SDK_LAKE" --mathlib "$MATHLIB_ROOT" --imports build/imports --out replay-output`.

At the committed source snapshot, the owner compilation and portable replay are complete; independent review receipts are maintained separately. Evidence records retain their original stage paths and hashes. Source-only negative mutations do not claim native ELF/ABI validity.

Accounting: the certificate CLI and abstract caller use the low primary source closure. The separately reused raw diagnostic CLI adds its 11-line NewTextMain source to the selected-source inventory; its complete cone is 42 modules / 5539 physical / 4897 nonblank. The 51-line shared PathOrderMeaning is counted once in the abstract closure. The 15-line optional high PathOrderProjection compatibility file is outside the low primary closure; its source and affected reverse-client audit are charged separately. The older 10-file / 619-line checkpoint excluded the subsequently published raw diagnostic caller.

## Entrypoint correction successor

The script-only successor to baseline `1b0d1c9` resolves input/output paths before entering the mathlib directory. `tests/entrypoint.py` executes the exact README arguments from a temporary caller directory, then exercises relative paths containing spaces, rejected requests with absent/existing destinations, and usage errors. Actual certified bytes remain `a08d891d9f421b443a55a17d67090169c56a760787b10c40d98a919b69e50886`; source/proof modules are unchanged. `evidence/entrypoint-relative-replay.json` records the execution.

`tests/parent-schema.py` reuses the supplied established imports through both accepted catalogue schemas, checks all 54 selected modules were reused only under complete source-ancestry identity, and checks ambiguous schemas and mismatched artifact hashes reject. Its synthetic schema adapter tests the reader, not the independent consistency of the supplied parent. The independent baseline seal remains separate; this successor performs no new Lean proof compilation. The prior package manifest is preserved verbatim in `evidence/entrypoint-baseline-MANIFEST.json`.
