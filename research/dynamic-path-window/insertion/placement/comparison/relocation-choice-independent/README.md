# What the relocation reader protects

On the supported AArch64 ELF64 family, the stored-text and vacant-tail RUNPATH writers preserve the symbol name addressed by **every raw symbol ordinal in each elected RELA row**. The executable reader returns two ordered lists, one for the MAIN table and one for JMPREL. Repeated entries remain repeated. Each element carries the raw ordinal and either NoName or the bytes of a named string, which may be empty. The existing caller also verifies requested RUNPATH and retained string references and the names in the runtime-associated DYNSYM section. The additional reader finds symbol cells through runtime mappings independently of the section's declared count. [Prior caller and section-count counterexample](../runtime-symbol-runpath-choice-independent/README.md)

## What the theorem consumes

On frozen source 740cd4bb, `RelocationNames.useful` proves that a source `Ready` gives an actual successful `RelocationNames.set` result whose emitted bytes satisfy both observations. The source Plan re-reads the ELF identification/header, program headers, unique file-backed DYNAMIC and each selected RELA range. It checks the source symbol-table address and 24-byte stride, mapped string-table bounds, and a file-backed cell and terminated name for each raw ordinal. Alternative realization resources are the prior writer's source conditions and disjoint source footprints for that branch's actual writes. The setter tries stored first and falls back on any stored refusal. Its result type carries the prior effect. The theorem adds relocation retention for the same computed bytes. The sufficient source condition and the theorem concern these two placements. No target read/check success appears in `Ready`. [Frozen compiler source and complete project import edges](compiler-dependencies.json.gz)

Apt has 33 MAIN and 25 PLT rows. Shortening SHT_DYNSYM to three entries leaves the first JMPREL row referencing ordinal 3. The previous fresh writer accepted that source and changed a nonzero-index empty name to `$ORIGIN/lib`. The reviewed writer instead refused and preserved an existing destination sentinel. A second shortened source accepted the stored `libc.so.6` writer and preserved the empty name; forcing the prior fresh branch changed that name. Pristine apt exercised each placement with a different request. Installed bluetooth-sendto accepted stored `libc.so.6` and declined the absent string. Both inputs were SHA-verified against separately installed files. The independent strict reader agreed with all returned ordinal/name occurrences on each tested successful output. [Ten matched setter runs, independent row reads, source and output hashes](replay.json.gz)

## Which observer answers which question

Swapping MAIN/PLT pointers and sizes on apt exchanged the lists. Giving both roles the same range returned that range twice. Swapping two PLT ordinals changed their order, and repeating one yielded a repeated element. Absence of MAIN and an explicitly present zero-length MAIN produced the same name list. Changing site, type and addend while preserving the raw ordinal left the name observation equal. The decoded RELA row itself distinguished those inputs. The profile declines REL, RELR and the elected Android packed tags. [Actual Lean role controls](roles.json.gz) · [Actual occurrence, name and field controls](replay.json.gz)

**This static protection can reject a file even when a particular loader ignores the ordinal.** In a freshly linked local AArch64 PIE on glibc 2.39, changing only the upper 32 bits of the first counted RELATIVE row from 0 to 7 or 4294967294 preserved the observed process exit 8. The static Lean reader distinguished ordinal 7 and rejected the unmapped ordinal. Changing only the JUMP_SLOT ordinal from 6 (`chosen`) to 7 (`other`) changed exit 8 to 14. On a copy of apt with just that unmapped RELATIVE ordinal, the prior setter still emitted fresh bytes and the relocation-aware setter refused before writing. The native run distinguishes one glibc execution path and makes no claim of ABI validity for the mutated ordinals. glibc processes the counted relative prefix without indexing the symbol table; the AArch64 relative routine uses the load address and addend. Eager JUMP_SLOT resolves the symbol. [Counted relative loop](https://github.com/bminor/glibc/blob/ce65d944e3/elf/do-rel.h#L99-L122) · [AArch64 relative and JUMP_SLOT code](https://github.com/bminor/glibc/blob/ce65d944e3/sysdeps/aarch64/dl-machine.h) · [Native fixture source](native_control.py)

## Cost and verification

| Frozen project-local root | Modules | Physical | Nonblank |
|---|---:|---:|---:|
| Prior strong symbol CLI | 169 | 18,865 | 17,105 |
| Relocation-aware CLI | 176 | 19,479 | 17,633 |
| Public useful theorem | 185 | 20,187 | 18,304 |
| Public useful theorem and actual CLI | 186 | 20,200 | 18,317 |

The CLI adds 614 physical lines of transitive project source under a stronger contract and narrower source admission. There is no production retirement or demonstrated reduction. `lean --deps` enumerated actual compiler imports, including meta imports, on recovered Lean 4.36.0-rc2 and the matching mathlib checkout. Each mutually shared source counts once per root union. SDK/mathlib library sources, diagnostic scripts and fixture C are outside the project-source column. This measures neither executable size nor timing. The earlier rehome and independent-removal callers use different profiles and observers. [Full root unions](cost.json) · [Compiler-derived dependency graph](compiler-dependencies.json.gz)

Twenty fresh modules were checked against all 398 established parent sources/artifacts. All 8,150 available project bindings matched at their compilation stages, including all 2,833 actual transitive bindings for the fresh modules. Every one of 480 owned declarations passed the project axiom audit and all twenty compiled without warnings at 200,000 heartbeats. Diagnostic modules are charged separately in the inventory. [Module audits](verification.json) · [Per-build initial bindings and artifact hashes](all-bindings.json.gz) · [Prior verified parent](../runtime-symbol-runpath-choice-independent/README.md)

For replay, supply the recovered SDK's absolute Lake path, the pinned mathlib directory, a coherent relocation package imports directory, the frozen relocation sources and the strong symbol CLI's source directory. The fixture runner requires AArch64 glibc, a C compiler and the exact apt/bluetooth binaries identified in its input hash checks. It creates each destination under a new temporary directory in OUT and invokes the shared CLI using relative paths containing spaces.

```sh
python3 replay.py --lake "$LAKE" --mathlib "$MATHLIB" --imports "$IMPORTS" --relocation "$RELOCATION_SOURCES" --symbols "$SYMBOL_SOURCES" --out "$OUT"
python3 roles.py --lake "$LAKE" --mathlib "$MATHLIB" --imports "$IMPORTS" --out "$OUT"
```
