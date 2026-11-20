# Imported TLS and IFUNC source review

Exact product: ffeeac40dd7176963a99829b45953148cf7ad127, `/tmp/patchelf-import-foreign-native-Omf7Un55/repo/lean`.

The current `PathVersionNeeds.imported` returns `none` for any source symbol type above 2. Therefore STT_TLS=6 and STT_GNU_IFUNC=10 are omitted, rather than rejected. `RuntimeNameCounts.relaNameUses64` already captures R_AARCH64_TLSDESC=1031 and its nonzero symbol ordinal. The ordinary declared-symbol filter subsequently removes its binding observation.

`Types.lean` calls those exact production functions. Source NOTYPE/OBJECT/FUNC declarations consult the supplied version reader; TLS and IFUNC declarations return `none` without consulting it. A synthetic actual encoded 24-byte TLSDESC RELA record is correctly acquired as `(role0,type1031,ordinal1)`. `types.log` records the executed discriminator; no native fixture or product build was duplicated.

## Loader distinction

The pinned upstream glibc 2.39 files and SHA256 are recorded in `source-pins.json`. In `sysdeps/aarch64/dl-machine.h`, `RESOLVE_MAP` receives the selected version before the TLSDESC switch. TLSDESC uses the resolved provider's module and TLS offset, or an undefined-weak descriptor. A changed version binding can therefore select different TLS contents while the original requested symbol name remains equal. TLS st_value zero is meaningful; `dl-lookup.c` explicitly permits it. TLS address/module/offset equality is not the requested retained observation when layout or providers deliberately change.

IFUNC invocation is decided by the resolved provider symbol's type after lookup. A consumer's undefined STT_FUNC can resolve to a defined STT_GNU_IFUNC; only adding consumer type10 to this checker does not prove an IFUNC resolver's result is invariant. Source STT_GNU_IFUNC is also silently omitted today. Local IRELATIVE intentionally has no named-symbol lookup and is excluded by the current use acquisition; retaining its addend does not prove equivalence of arbitrary resolver execution.

Actionable correction: retain the imported name/info/other/version binding for TLS and IFUNC declarations whenever an actual supported named relocation uses them, preserving the existing source-derived roles and ordering. Keep claims at selected lookup requests and retained relocation/type information. Do not conflate consumer declaration type with provider definition type, or claim all dynamic TLS allocations/resolver results from this finite import tuple. The native versioned TLS discriminator is owned by root; version_binding_public owns the production correction.

Sources: https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/aarch64/dl-machine.h and https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-lookup.c . ABI background: https://github.com/ARM-software/abi-aa/blob/main/sysvabi64/sysvabi64.rst (IFUNC dynamic resolution and TLS addressing). No source quotations are reproduced here.

## Kernel law and replay

`Kernel.lean` proves on the actual `imported` function that a source type greater than 2 produces `ok none`, for every supplied version reader. The theorem has only standard axioms. The concrete TLS6/IFUNC10 and matched ordinary type results are separately executable controls in `Types.lean`; they are not presented as native loader tests. Initial direct `rfl` attempts failed, and the second proof needed an explicit final definitional equality; original failed logs remain in `failed-kernel-attempts.txt`. No failed declaration receives proof credit.

This is an additive review on research base `9277a95e`. The neighboring [TLS native evidence](../tls/README.md) owns the actual 35→88 observation. This packet owns no production fix or normal build. It adds 19 executable-control lines and 10 proof lines; no source retirement or complete compiler-cone comparison is claimed.

From a clean packet extraction, supply a coherent compiled ffee product root and external Cli import root. The script checks the two actual production source hashes and creates a new result directory:

```sh
python3 replay.py --lean /path/to/lean-4.29.1/bin/lean \
  --product-source /path/to/ffee/repo/lean \
  --lean-path /path/to/ffee/repo/lean/.lake/build/lib/lean:/path/to/Cli/.lake/build/lib/lean \
  --output /new/replay-output
```

Original loader source: [glibc 2.39 AArch64 relocation](https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/aarch64/dl-machine.h#L186), [provider type filtering](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-lookup.c#L70). The pinned downloaded hashes are in `source-pins.json`; whole loader files are not duplicated. Product source identifiers are `ffeeac40:lean/Patchelf/Elf/PathVersionNeeds.lean` and `ffeeac40:lean/Patchelf/Elf/RuntimeNameCounts.lean`, with full SHA256 in `production-pins.json`. The inherited product artifact ancestry is not independently recertified by this small replay.
