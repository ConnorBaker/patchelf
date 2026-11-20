# Resolved i386 version references

This797e1886-based production successor compares imported version requests,
instead of requiring identical VERSYM encodings for those imports. It uses the
same actual `MappedVersym.roles` and `MappedRequirements.roles`; it introduces
no alternative ELF decoder or writer. `MappedRequirements.check` resolves the
acquired halfwords through their own actual requirement role.
`MappedRequirements.repair` returns its existing provider-word candidate when
that check passes, and otherwise retains the prior byte-index restoration
fallback. The normal `--replace-needed ... --output ...` caller consumes both.

The rule is deliberately scoped. An undefined GLOBAL/WEAK symbol with default
visibility and masked index greater than1 can use a resolved nonzero-hash
VERNEED request. That request contains provider, both observed version-name
views, hash and the auxiliary hidden flag. Later matching auxiliary slots win.
VERSYM's reference high bit is masked. Startup requirement flags remain in the
separate complete `MappedRequirements.meaning` comparison; they are not fields
of glibc's selected relocation request. Every special0/1, defined symbol,
non-default visibility, unresolved/zero-hash slot retains its full raw index.
Any own DT_VERDEF disables the quotient for that role. Thus defined/export and
unversioned/default-selection cases are not silently generalized from imports.

`VersionReference.imported_has_slot` proves that an observed imported binding
has an actual selected nonzero-hash request. `binding_imported` gives the
constructive converse on the stated supported profile. These are Lean laws of
the executed interpreter, not a formal C/glibc refinement or a universal
source-useful theorem for the CLI. Runtime validation uses independently
reopened source and target bytes. Input byte safety alone does not guarantee
external version availability or successful symbol lookup.

## Primary-source basis

The exact upstream glibc2.39 tag resolves to
`ef321e23c20eebc6d6fb4044425c00e6df27b05f`; hashes/URLs are in
`primary/pins.json`. The tested guest loader reports UbuntuGLIBC2.39-0ubuntu8,
so its downstream patches are not asserted byte-identical to upstream.

* [LSB symbol versions](https://refspecs.linuxfoundation.org/LSB_5.0.0/LSB-Core-generic/LSB-Core-generic/symversion.html)
  distinguishes local/global reserved identifiers from version-name references.
* [dl-version.c](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/elf/dl-version.c#L197-L355)
  checks requirements, including WEAK, then fills masked-index request slots
  in chain order. Defined versions can overwrite slots afterward; the new
  quotient excludes that case rather than omitting it.
* [i386 eager relocations](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/sysdeps/i386/dl-machine.h#L488-L496)
  and [lazy relocation](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/elf/dl-runtime.c#L71-L78)
  mask the reference halfword. Auxiliary hidden, not that masked reference bit,
  participates in the request passed to lookup. The scoped nonzero-hash rule
  avoids equating lazy's absent-request case with eager's zero-hash record.
* [dl-lookup.c](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/elf/dl-lookup.c#L89-L159)
  uses request name/hash and distinguishes hidden/default fallback and provider
  context. Equal version spelling by itself is insufficient.

## Reproducible controls

`replay.py` accepts explicit source, provider, old/candidate binary, qemu,
sysroot and fresh output directories. It pins the original sparse fixture hash,
checks pre/post source identity and refusal sentinels, and independently runs
lazy and NOW guest executions. No input/output path is reused. The original
input is the published runtime-needed fixture with its final loader-view
VERNEED/VERSYM coordinates; its exact hash is in the runner and receipt.

For the equal-version sparse variant, index8 and58 both identify VER_1 with
identical hash. The old CLI refuses because no stable byte spelling of the
original index sequence exists. This successor publishes successfully:
reference8→58, unchanged VERSYM pointer0x85a2 and unchanged file size. The only
changed byte positions are0x3f58 (section/raw NEEDED),0x55a4 (mapped vn_file,
also the reference index), and0x6f58 (runtime NEEDED). No string or new storage
is allocated. Both guest modes return35 before and88 after the requested
provider replacement. The same positive works when the second auxiliary has
WEAK set; the complete startup requirement chain is unchanged by the edit.

Different selected names, hashes or auxiliary hidden flags still refuse. An
unchecked distinct-VER_2 candidate fails symbol lookup with exit127. A separate
unused missing-version requirement is fatal with flags0 but succeeds with
WEAK2 and a warning, even though the live import still uses index8. This
separates startup flags from selected lookup arguments. The malformed-hash
source is reader-safe but already fails the loader before editing. Special0/1
controls retain their existing representation. Eleven pure controls additionally
cover reference/auxiliary hidden distinction, provider/hash/name differences,
defined/default cases and duplicate-slot priority.

## Verification and cost

Warm source-reverse from the established797e1886 parent rebuilt11 modules and
retained73 whole-source/artifact-identical ancestors. `capture.py` follows
compiler `--deps`, including meta imports and Cli, verifies every actual source
reverse dependent in that Main closure, and captures1271 transitive project binding relationships.
The complete Main source cone grows83/26027physical/23307nonblank to
84/26125/23390: +98physical/+83nonblank. There is no retirement or concision
claim. All103 declarations owned by the two affected modules pass the standard
axiom audit; strict default200k checks and eleven pure controls pass.

The symbol-count acquisition domain is inherited from797e. In particular,
external GNU-hash exports omitted by that older count are not repaired here.
The separate integrated acquisition fix must be consumed before asserting that
broader export coverage. This packet is the bounded import-equivalence change,
not an upgrade of the historical full ELF/loader contract.
