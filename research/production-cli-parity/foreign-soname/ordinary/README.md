# Ordinary foreign SONAME packaging

Historical 756 evidence, held after a raw-operand defect. The [corrected cce and joined source controls](successors/README.md) supersede its candidacy; original receipts remain intact.

Candidate `756c02e7a3f731677b7adf4a710ee98da733fc23`, on source-bound parent
`136f2c8e`, changes the real ELF32 ARMhf and big-endian ELF64 s390x SONAME
through the shared class-selected interpretation and allocator. Its Lean tree is
`ba635bcd31ed955fe1d07d29a9b5a5872493af3f`. It is candidate evidence, not a claim
of complete upstream parity or a source-useful success theorem for this command.

The selected prior `eed16cfa` CLI rejected these ordinary requests with
`not64Bit` / `notLittleEndian`; its foreign RUNPATH command already succeeded.
A hashed library SONAME followed by a RUNPATH edit is a normal package relocation
request. Upstream is pinned master `2b4b49d36b62690860414dd127f567be4f1f3208`;
`src/patchelf.cc:1630` ignores non-ET_DYN, selects the last SONAME, distinguishes
absent from present empty text, replaces that occurrence, or prepends a new row.
The candidate preserves those meanings while allowing source-stored strings.

`ClassSoname.setClassSoname` observes the linked and actual runtime strings
independently. Its source-stored route uses the existing licensed byte-assignment
writer, retaining other sections, string pools and owned program payloads.
New text uses `ClassPlacement.insertDynamicString` with a last-SONAME replacement
mode. That allocator retains its common-DYNAMIC/pool, mapping, alignment and
protection-page profile. Distinct source tables can select stored names separately;
new long spellings on the split-table countercontrols explicitly refuse without
publishing an output. A linked-only identity is insufficient. The root-owned
[link-client control](../link-client/check.py) separately tests this distinction.

A grouped new SONAME and initially absent RUNPATH reserves both strings in one
pool allocation, then licenses the new path row against that actual intermediate
source. This avoids a second full pool relocation exhausting the ARM page resource.
Reservation changes allocation resources, not the requested SONAME meaning.
Foreign dispatch supports this group, force-RPATH, optional interpreter and
listed print/debug controls; other flag combinations retain their existing
explicit dispatch behavior. Normal ELF64 little-endian SONAME dispatch is unchanged.

The fresh Lean 4.29.1 build removed the entire project `.lake/build`, retaining only
the pinned Cli package dependency cache. All 98 project modules in the actual
library/CLI closure rebuilt (195 jobs), without warnings/errors. The 99-file
source inventory also includes one unimported SpliceSimprocTest, explicitly
excluded from compilation in [the receipt](build-receipt.json).
Frozen executable SHA256:
`6f92241aa6c95459090cda93b7d1d9535675402f8e526cd24c257ef027cc9b44`.
No new proof or production module retirement is claimed: 93 new runtime lines,
46 added dispatch lines, and net seven allocator lines against `136f2c8e`.

## Real package and external observations

The two actual libraries come from official Debian stable zlib packages:

- [ARMhf package](https://deb.debian.org/debian/pool/main/z/zlib/zlib1g_1.3.dfsg+really1.3.1-1+deb13u1_armhf.deb), archive SHA256 `b16974b6df584157f5d2bb0f3a75e6688ee6d39f7b7f7e9261b445933e7c12ad`; library SHA256 `3be252240c726af7af9a54e385e660c6302e0d31610231340fa0da118efa252b`.
- [s390x package](https://deb.debian.org/debian/pool/main/z/zlib/zlib1g_1.3.dfsg+really1.3.1-1+deb13u1_s390x.deb), archive SHA256 `b1ba54fa14d8bd9ecb4ef322ca4bc5abb67a68ce5914712bacd401b122d959e5`; library SHA256 `fa0716c8ae604688134746e733229bfda395f48acab5c3b831fb13544396f8c2`.

[18 matched cases / 36 editor invocations](results.json) pass: both architectures,
identity, short and longer hashed names, present empty, source-stored name,
absent SONAME, absent-to-empty, and grouped RUNPATH/RPATH. The absence control
changes the source SONAME tag to DT_DEBUG without changing its extent. An
independent class/endian decoder starts from each output's actual SHT and PHT,
requires runtime strings to terminate within DT_STRSZ, checks requested names
and retained dependency/path names, and verifies identity bytes. For every ARM
nonempty result GNU ld links a new consumer and its emitted NEEDED is the requested
SONAME. This linkage observation is distinct from loading that consumer.

[Eight genuine s390x guest calls](s390x-results.json) pass: upstream and candidate
identity/short/long/grouped outputs. The cross linker emits the requested NEEDED;
the matched Debian glibc 2.41-12+deb13u5 loader, under QEMU s390x, maps the precise
edited library from an isolated search directory. The client then actually calls
`zlibVersion@PLT` and checks all six bytes of `1.3.1\0`. Tool, loader, libc, source,
client and emitted-library hashes are recorded. These finite calls are not whole
loader or ABI adequacy, nor evidence about arbitrary split or malformed sources.

## Portable replay

Extract the named official packages. Supply the actual libraries and executable
paths explicitly; the runners assert both original library hashes and input
immutability. Every work directory must be new.

```sh
python3 check.py --arm "$ARM_LIBZ" --s390x "$S390X_LIBZ" \
  --editor "$LEAN_PATCHELF" --upstream "$CPP_PATCHELF" --work "$NEW_WORK"
python3 guest.py --library "$S390X_LIBZ" \
  --editor "$LEAN_PATCHELF" --upstream "$CPP_PATCHELF" \
  --assembler "$S390X_AS" --linker "$S390X_LD" --tool-libs "$HOST_TOOL_LIBS" \
  --qemu "$QEMU_S390X" --loader "$S390X_LD_SO" --glibc "$S390X_GLIBC_DIR" \
  --work "$NEW_GUEST_WORK"
```

The guest runner invokes the supplied loader directly, disables its cache, and
uses the supplied matching glibc directory. The assembler/linker are host tools;
the resulting client and library are s390x. No implicit host execution of a guest
binary, private absolute import, environment snapshot or timing inference is used.
