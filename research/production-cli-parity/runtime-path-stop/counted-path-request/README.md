# Counted operands and loaded path roles

This is a diagnostic alternative realization, not a production implementation or a source-usefulness theorem. It constructs all **24** four-source × three counted-byte requests × RUNPATH/RPATH outputs. Each passes the actual ba409658 path/symbol observer, a separately compiled `dlopen`/`dlinfo` counted read, the loader-selected first-NUL read, the linked full counted read and a call to the retained `stub` symbol. Exact outputs reproduce from the archived inputs.

The original inputs independently vary linked and loaded path presence (`p0m0` through `p1m1`). They come from the shared [sorted mapped-path generator](../public-symbol-choice/mapped-paths/make.py). These are controlled ELF program-view variants of a linked, callable AArch64 DSO; this packet does not establish full ABI conformance. The archive preserves the four actual original inputs, not outputs of an earlier remove command.

| Request | Exact operand bytes, hex | Loader text |
|---|---|---|
| head | `007461696cfe` | empty |
| mid | `2f70007461696cff` | `/p` |
| same | `2f696e646570656e64656e742f73756666696369656e746c792f6c6f6e672f6c6f6f6b75702f7061746800737566666978` | `/independent/sufficiently/long/lookup/path` |

The final NUL appended to each counted operand is additional storage. Bytes following the first NUL are a separately checked wire obligation; they are not part of the loader's path text. `Observe.lean` uses the actual production `pathNameSource` and `PathOccurrences.check`, including original/target symbol-name equality. Its successful check alone does not certify the beyond-NUL bytes. `read.c` and `linked_counted` test those independently.

## Realization and owner binding

`construct.py` copies the complete old shared 81-byte pool to the original RX end, file/VA504, then appends the counted operand and NUL at index81. It grows that LOAD's file/memory size, updates the original linked pool row's address/offset/size, and adjusts STRTAB/STRSZ plus the path occurrence in each independently elected linked/runtime DYNAMIC. The original live nonpath row order is retained. It keeps file size, original pool bytes and DYNAMIC coordinates. Source-derived page worlds4096 and8192 both elect runtime table73488; the linked table is65296. The constructor checks the new interval is unused zero backing and avoids other declared file payloads and subsequent nominal LOADs. These finite checks are a bounded construction profile, not a general page-layout theorem.

The original symbol bindings are also transported: `.symtab` table9 ordinal3 is local STT_SECTION, `st_shndx=3`, `st_value=416`; the elected pool moves to504, so this value becomes504 with the same pool-relative offset0. `owners.py` reopens all24 actual outputs using original table/owner records, checks that equation, and checks all other symbol records remain identical. This explicit section metadata change is distinct from the native function/name observations. The fixture's `stub` is only a returning assembly function; no integer return value is specified.

## Recorded normal-command comparison

Both editors receive actual `--set-rpath @operand --output target source`, with `--force-rpath` for RPATH. No shell escape stands in for NUL. Production ba409658 accepts3/24; all three have the desired loaded first-NUL path, and two retain the full counted bytes in both roles. Upstream accepts24/24;14 have the desired loaded first-NUL path and both full counted wires. The constructive24 succeed under all these checks. Acceptance and target readback are recorded separately; this is not a claim about every effect of either editor.

The paired decoy uses genuine `2f70007461696cff` versus literal `2f705c307461696cff` (`\\0`, no NUL). On `p1m1`, production accepts both RUNPATH forms and the literal RPATH form, but refuses genuine-NUL RPATH. The successful genuine-NUL RUNPATH has loader text `/p` while the counted reader also sees its suffix. All exact stdout, errors and target hashes are preserved in compressed receipts.

## Portable replay

Requires native AArch64 glibc, Python3, a C compiler, the pinned Lean4.29.1 SDK, and **caller-supplied source-consistent ba409658 production/Cli imports**. This packet does not rebuild production or substitute its observer. Supply the ba409658 executable (recorded SHA `ec3b20c9b6e1224d205935c98342490173e8c65a8ad0b12f235e431f9786add3`) and optional pinned upstream binary (recorded SHA `2e9661649bcdbef36a4e8dd664848a87467a4fbf20d58f26a9d41fc9465960a9`). Directory arguments below must be fresh. Run from this directory:

```sh
mkdir "$INPUTS"
tar -xzf sources.tar.gz -C "$INPUTS"
python3 replay.py --sources "$INPUTS" --editor "$EDITOR" --cpp "$UPSTREAM" \
  --lean "$LEAN" --lean-path "$PRODUCTION_IMPORTS:$CLI_IMPORTS" --out "$RESULTS"
python3 compare.py evidence/owner-repaired.json.gz "$RESULTS/report.json"
python3 owners.py "$RESULTS/report.json" "$OWNER_REPORT"
python3 decoy.py --source "$INPUTS/p1m1.so" --editor "$EDITOR" \
  --reader "$RESULTS/read" --path-reader "$RESULTS/path" --out "$DECOY_RESULTS"
```

`replay.py` compiles the Lean observer and both native readers anew, and calls the shared first-NUL reader source rather than duplicating it. All four input hashes are checked before and after edits. `pins.py` records recursive actual `lean --deps` source/artifact bindings and compares production source bytes with Git ba409658; its recorded census is82 project sources including the14-line observer. This is not an independent cold production build or a proof that every inherited artifact was compiled from those source bytes. The source-consistent parent build is supplied by the production owner. Tool versions, receipts, source counts and hashes are bound in `manifest.json`; temporary paths in historical receipts are provenance, not required dependencies.

Failures are retained: the first replay used a research base missing the shared client; the second mistakenly treated assembly `ret` as returning42; the third passed path checks but omitted the section-symbol owner update. Only the repaired24 and its clean replay support the final result.
