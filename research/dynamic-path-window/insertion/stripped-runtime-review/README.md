# Stripped runtime-role scope review

A PT_DYNAMIC/DT_PLTGOT observer is a useful new **file-view contract**, but cannot recover all observations of the earlier named-section insertion contract. It must not be advertised as a compatibility replacement for that full Effect. This review creates no writer and executes no inspected ELF object.

## Decisive controls

The exact original no-spare source `a471922c…` already separates the two GOT roles:

| Source-derived referent | VA | File offset | First word |
| --- | ---: | ---: | ---: |
| Selected DYNAMIC | 130528 | 64992 | tag 1 |
| Named `.got` | 131008 | 65472 | 130528 |
| `DT_PLTGOT` / `.got.plt` | 131048 | 65512 | 0 |

The pinned AArch64 ABI defines DT_PLTGOT as `.got.plt`, separately describes `.got`, and qualifies the `.got[0]` dynamic-root convention. Thus interpreting PLTGOT[0] as the previous named GOT root is refuted by the original source itself. [ABI lines1078–1133](https://github.com/ARM-software/abi-aa/blob/9f9e067e6c6a5d3c5c8326756500cdbd940b8ff7/sysvabi64/sysvabi64.rst#L1078).

Actual shared Lean `runtimeHeader`, `readPrograms`, `readDynamic`, selector3 and mapped8/scalar reads returned **root130528,25 live rows,PLTGOT131048/off65512/value0** for all three controls. The Python parser independently confirms the complete ordered DYNAMIC rows and PLTGOT observation are identical.

| Input | Actual earlier Boundary/watch/sites |
| --- | --- |
| Original `a471922c…`,71216 bytes | All succeed; original watch130944/64 |
| GNU `strip --strip-all`, `dd620f39…`,67432 bytes | Boundary and same watch succeed; sites fail `unique SYMTAB missing` |
| Original with section-header descriptor disabled, `d8974806…`,71216 bytes | Runtime reads succeed; Boundary refuses its named-section profile |

The last is a deliberately synthetic section-header-free control, not a claim about what GNU strip removes. `controls.json`, `lean-replay.log`, `source-pins.json` and compiler/audit records pin exact files and source. The diagnostic leaf compiled at default200k, warning-free, all12 owned declarations with standard axioms only. This does not prove the new candidate observer or a writer's useful acceptance.

## What the runtime roots can recover

| Earlier observation | Recoverable without sections/static SYMTAB? |
| --- | --- |
| DYNAMIC runtime root, declared extent/flags and first-NULL ordered entries | Yes, from actual PHT and mapped bytes, under the runtime reader's existing finite profile |
| Runtime string pool address/size and strings | DT_STRTAB/DT_STRSZ can identify this; not the static pool's section ownership/link identity |
| Optional PLT-GOT address and first mapped8 file bytes | Yes when unique selector and mapping succeed; first word need not name DYNAMIC |
| Named `.got[0]` root, `_DYNAMIC`, selected DYNAMIC/pool local section symbols | No: these are separate source-elected symbolic identities and may be absent after stripping |
| Original adjacent allocated PROGBITS watch | No automatic election: the old watch depends on section kind/flags/address/size. A caller may explicitly elect a runtime byte window under a different contract |
| Exact allocated executable PROGBITS code ranges | No: an executable LOAD also includes other bytes/padding; it does not determine old section boundaries |
| PHT link/coherence and rounded RELRO intervals | Their PHT geometry can be interpreted without sections. Successful DYNAMIC/PLTGOT reads alone do not establish these conditions |

The actual old observer [elects its watch through a section](../InsertionContext.lean#L14), [requires static/named sites and GOT file/memory agreement](../InsertionContext.lean#L32), then checks pre-seal write access, nominal/rounded RELRO and PHT coherence. [qualifiedSites](../../PathWindowEdit.lean#L42) separately requires local `_DYNAMIC`, the named `.got` root and a section symbol; [poolSectionSite](../../PathWindowEdit.lean#L31) also requires the linked pool's section symbol. Missing evidence is not recoverable by guessing an integer word.

## Phase and scope cautions

Pinned glibc takes the DSO runtime dynamic pointer from PT_DYNAMIC and records that segment's write flag. This does not show that every old symbolic consumer has been preserved. [dl-load lines1106–1116](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/elf/dl-load.c#L1106).

In lazy setup it obtains DT_PLTGOT, may read slot1 and writes slots1/2. Preserving only the first file word does not establish loaded memory after these writes, write permission for24 bytes, lazy binding or RELRO correctness. [AArch64 dl-machine lines67–100](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/sysdeps/aarch64/dl-machine.h#L67). RELRO is applied later with page-rounded boundaries; it is not implied by finding a file-backed referent. [dl-reloc lines349–369](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/elf/dl-reloc.c#L349).

Recommendation: expose the narrower runtime observation as such, retain the old named contract where elected, and prove only the actual file-read and operation effects implemented. Do not silently delete old registered observations, infer absent hidden code references, or claim native loader equivalence from these controls. All primary files used here were independently rehashed against `primary-pins.json`; no fresh upstream-version claim is made.

## Replay

Use the source-consistent named-insertion313 bundle/build named in the parent useful-public-insertion package. The script verifies every selected source/artifact hash, three exact consumer-source pins, SDK/mathlib and the immutable input. Inputs and outputs are distinct, and the output directory must be new.

```sh
python3 replay.py --bundle BUNDLE --build BUILD --lake PINNED_LAKE --mathlib PINNED_MATHLIB --strip AARCH64_GNU_STRIP --out NEW_OUTPUT_DIRECTORY
```

This runs the same actual Lean file readers and old source observers; it never executes the inspected target files. The synthetic source qualifier and raw file observations are not general ELF/ABI validity claims.
