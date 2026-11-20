# Counted raw NEEDED operands on actual packages

Production candidate **ef5177a98a165472045bd28f92055765b7e7c6b8**, parent
**f233c0b6b995fbfb63b0361d1814db236a038550**, preserves byte operands for
`--add-needed` and `--remove-needed` in both typed and class-aware dispatch.
Frozen executable SHA256:
`9eae6cb185e5f561bb902768fa217dafdad08332999833362c62359e77bf3655`.
This is a candidate, not an upstream parity or whole-ABI proof.

Upstream source is **2b4b49d36b62690860414dd127f567be4f1f3208**.
Its [argument reader](../../../src/patchelf.cc#L3065) preserves the complete
response-file body, including embedded NULs; [option dispatch](../../../src/patchelf.cc#L3197)
inserts counted strings into sets. [Addition](../../../src/patchelf.cc#L2144)
copies all counted bytes and emits ordered new rows before existing dependencies.
[Removal](../../../src/patchelf.cc#L1974) compares the complete request against
each selected source C string. Consequently `lib FF .so` differs from literal
UTF-8 U+FFFD, and a counted `lib FF .so NUL tail` removal does not match its
visible prefix. The native reference version is 0.19.3, SHA256
`2e9661649bcdbef36a4e8dd664848a87467a4fbf20d58f26a9d41fc9465960a9`.

The shared argv/response-file reader introduced for SONAME now supplies these
operations. String compatibility wrappers remain for internal callers. Shared
`nameSet` deduplicates and orders unsigned bytes, with a compiled membership
theorem. Foreign multi-add reserves the complete batch once, then consumes the
existing licensed stored-row constructor. That constructor and its source-role
reader moved from ClassSoname to ClassDynamicRows without changing their names
or bodies. This avoids repeatedly allocating the whole pool. Full source-only
success/effect theorems for arbitrary nonempty raw NEEDED requests remain open;
the existing empty-request path-removal theorem is a different contract.

[Packaging results](packaging.json) cover **48 requests / 96 candidate-reference
invocations** on actual ARMhf ELF32LE, s390x ELF64BE and native AArch64 ELF64LE
zlib libraries. Both linked and runtime string pools are independently decoded,
with runtime strings bounded by declared DT_STRSZ. Cases include raw FF, genuine
U+FFFD, invalid-FE response filenames, counted NUL bodies, duplicate/set ordering,
two counted strings with the same visible prefix, removals, no-ops, and composed
SONAME/RUNPATH/additions. Inputs remain unchanged and failing publication leaves
an existing sentinel intact. There are 88 successful output interpretations,
six expected missing-response errors and **two known foreign profile refusals**.
Two extra prior-candidate comparisons establish that those refusals already
occur on the same parent and bytes. Upstream accepts them: changing SONAME on
the C++-prepared RW-pool source remains outside the conservative allocation
profile. Standalone removal on that very source succeeds. No protection guard
was weakened to hide the limit.

[Six prior countercontrols](prior-countercontrols.json) distinguish this fix
from the actual f233 executable on the same sources: raw FF addition previously
emitted U+FFFD, and raw FF removal selected the U+FFFD row instead. The successful
candidate rows agree with the native reference in the packaging controls.

[s390x native guest results](s390x-guest.json) cover **14 paired controls**:
12 actual `zlibVersion()` calls return exactly `1.3.1` including NUL; two deliberate
missing-U+FFFD provider cases fail naming that exact dependency, even though a
raw-FF provider exists. GNU ld's child NEEDED follows the real library SONAME.
Other controls remove either raw or Unicode names from the same prepared source,
consume the counted response name, and compose raw SONAME with raw addition.
These use QEMU and the matched Debian glibc; they establish these finite loader
observations, not arbitrary program equivalence.

ARMhf and s390x inputs are Debian package
`zlib1g_1.3.dfsg+really1.3.1-1+deb13u1_{armhf,s390x}.deb` from
`https://deb.debian.org/debian/pool/main/z/zlib/`. Extracted hashes, native input,
all editors and guest tools are in the reports. No fixture needs a private
repository import. With extracted inputs and tools, use a new nonexistent output
directory for each invocation:

```sh
python3 check.py --arm ARM_LIBZ --s390x S390X_LIBZ --native NATIVE_LIBZ \
  --candidate CANDIDATE --prior F233_EXECUTABLE --upstream UPSTREAM --work NEW_DIR
python3 guest.py --library S390X_LIBZ --candidate CANDIDATE --upstream UPSTREAM \
  --assembler S390X_AS --linker S390X_LD --qemu QEMU_S390X \
  --loader GLIBC_LD64 --glibc GLIBC_DIR --tool-libs HOST_CROSS_TOOL_LIBS --work NEW_DIR
```

[Build record](build.json), [complete reverse manifest](mandatory.json) and
[actual log](build.log) pin the clean successor build. All **561 facets of 33
source-reverse modules** were deleted from the established f233 parent before
the successful default **199-job** production 4.29.1 build. Every required module
was actually rebuilt, source/root-version hashes were checked unchanged, and
both control runners were repeated on the frozen executable. Independent full
transitive-binding review and the single owner's broader suites are separate
pending gates. The frozen source/build directory must remain immutable.

The seven production files change by **+123/-71 physical lines**, net **+52**;
no import or whole-project concision improvement is claimed. The frozen tracked
Lean inventory is 105 files / 31,725 physical / 28,584 nonblank; the Patchelf
subdirectory is 100 files / 31,581 / 28,455. Inventory membership does not imply
every file is in the actual executable closure. Research Python, receipts and
this prose are separate from those Lean totals.

Root independently reran the original compiler binding audit against the verified f233 parent. The frozen executable, 33 freshly compiled modules, 67 inherited modules, 688 product facets and 5,256 compiler bindings passed. [Root build receipt](root-bindings.json) · [Package runner](check.py) · [Guest runner](guest.py).
