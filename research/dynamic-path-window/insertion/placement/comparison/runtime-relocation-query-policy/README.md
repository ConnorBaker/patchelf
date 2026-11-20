# Runtime relocation name inputs, with an explicit policy

This successor factors the existing actual reader and Plan over `QueryPolicy`; it uses the same runtime ELF/PHT/DYNAMIC/RELA decoders, symbol-cell reads and stored/fresh writers. `RelocationPublic.useful` derives actual `set` success from source `Ready` and preserves the prior RUNPATH/declared-symbol-name effect plus ordered selected `(ordinal, Name)` observations. There is no target read/check or writer-WP premise in source applicability. The frozen conservative [all-encoded caller](../runtime-relocation-fields/README.md) is retained separately.

The CLI selects a bounded **ABI value-equation name-input profile**. Supported types are NONE (0 and ABI spelling 256), ABS64 (257), GLOB_DAT (1025), JUMP_SLOT (1026) and RELATIVE (1027). Only the three symbol-using kinds query names; NONE and RELATIVE do not. TLS, COPY, IRELATIVE/IFUNC, authenticated and other unlisted types refuse. As in the base, REL/RELR and listed packed table encodings refuse. An encoded zero symbol ordinal in a symbol-using kind still observes cell 0: this profile is conservative and is not claimed minimal.

NONE's value action is identity; RELATIVE's equation is B+A; symbol-using equations depend on resolved S and the applicable addend policy. The theorem preserves name inputs, not symbol binding/value, lookup resolution, evaluated relocation values or loader execution. Equal names alone do not fix S or context. AAELF64 leaves JUMP_SLOT RELA-addend handling to the platform. In particular, glibc's counted RELATIVE fast path differs from its generic eager loop, which can read VERSYM before architecture dispatch. ABI spelling 256 is not a claim of glibc dispatch acceptance. The separate eager-VERSYM observer/refinement is not included in this cut. [AAELF64 dynamic relocations](https://github.com/ARM-software/abi-aa/blob/main/aaelf64/aaelf64.rst#dynamic-relocations) · [glibc 2.39 generic relocation loop](https://github.com/bminor/glibc/blob/glibc-2.39/elf/do-rel.h)

Seven actual CLI cases passed: apt fresh, bluetooth stored and a shortened-table safe stored choice succeed with complete ordered name comparisons. A shortened-table fresh alias, unbacked JUMP_SLOT ordinal and unknown type refuse. Changing only an ignored counted RELATIVE ordinal to 0x7ffffffe now admits actual fresh insertion and retains all 29 MAIN and 25 PLT selected name observations. Source hashes, literal request bytes, refusal text and outputs are recorded in [the receipt](evidence/writer-controls.json). Those historical commands describe the owner run; use the portable procedure below for replay.

The shared `roleRead_transport` additionally proves an actual optional (virtual address, size, full typed row list) relation. It preserves role presence including present-empty. The public setter theorem in this cut exposes name observations; its full-row/eager integration is a separate caller obligation. Six finite [row controls](evidence/row-controls.json) compare actual readers: the tested apt and ignored-relative writer outputs retain full rows; deliberately changed site, type or addend (including NONE's unused addend) keep name inputs while changing rows. This is not a proof that name equality implies value equality or that full row equality is necessary.

## Scope and costs

The selected 21 sources total 1,480 physical / 1,350 nonblank lines, including codecs, proofs and two reader diagnostics. Fourteen changed/new source files are local; seven unchanged files reference the frozen base. Nothing is retired from production. Compiler-derived project cones (SDK/mathlib external) are:

| Root | Encoded-ordinal base | This policy | Delta |
| --- | ---: | ---: | ---: |
| Actual setter CLI | 19,479 / 17,633 | 19,515 / 17,667 | +36 / +34 |
| Public useful theorem | 20,187 / 18,304 | 20,273 / 18,386 | +86 / +82 |
| Theorem and setter CLI | 20,200 / 18,317 | 20,287 / 18,400 | +87 / +83 |

Each pair is physical/nonblank. These are different observation/admission profiles, not a matched reduction claim, executable size or timing. [Cost and membership](evidence/cost.json) · [Compiler-derived imports](evidence/compiler-dependencies.json.gz). `RelocationRowsControl` and Python support are separate diagnostics. Sources are owner-compiled warning-free with standard axioms/default recursion/200,000 heartbeats; independent successor verification is committed as `ee7a28d`: 17 fresh modules plus four exact codec ancestors, 502 total audited declarations, 2,868 actual transitive bindings with zero mismatches, and 20 matched CLI controls. Its actual-source hashes and independently derived costs match this cut. [Independent receipt](../relocation-policy-independent/README.md).

## Source reconstruction and replay

Use the pinned SDK/mathlib in the base's parent metadata. Source reconstruction requires repository Git objects, not private source paths:

```sh
python3 ../runtime-relocation-fields/reconstruct.py --catalogue sources.json --repo "$REPO" --out "$SOURCES"
python3 replay.py --lake "$LAKE" --mathlib "$MATHLIB" --imports "$COHERENT_IMPORTS" --sources "$SOURCES" --repo "$REPO" --apt "$APT" --bluetooth "$BLUETOOTH" --out "$NEW_OUT"
```

The replay checks exact installed-input hashes, reconstructs fixtures from committed `a875b963`, uses distinct source/output paths, rehashes inputs, kills timed-out process groups and compares every returned ordered name input. Supply a source-consistent compiled imports cut for these pins; reconstruction is not compilation. No raw generated object/compiler artifacts or private failed attempts are published. The broader three-placement/removal integration, phase-dependent loader observations and full executable-ELF/production goal remain open.
