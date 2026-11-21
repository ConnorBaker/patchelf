# First terminator and dormant string references on MIPS

The forced, versioned Linux MIPS32 stationary path setter checks unsupported dynamic consumers only before the first DT_NULL. It still checks every physical NEEDED, SONAME, RPATH and RUNPATH field for overlap with the old path spelling. Other architectures, requested operations, old symbol checks, versions, object reads and relocation checks retain their existing branches. The DYNAMIC table is separate from the licensed path window. The fitting write preserves the literal post-terminator rows even when their value happens to equal the old string index. A private tag interpreted by a separate client as a string index would need its own registered spelling observation.

The one-line production change is ded11872cca131233df36e0b2cdb1948384c9c6b on 35e6ec0003d379f3443e5a2aae55c608d6a07ec0. Normal project Main remains 105 modules / 29,838 physical / 26,769 nonblank source lines, plus the same two Cli sources. The existing Format.rows validates the declared extent, returns the ordered prefix on the first zero tag and rejects missing required termination. Only the unsupported-consumer check uses that already-read prefix length. The normal physical string-alias branch still visits the entire .dynamic section.

Pinned upstream 2b4b49d36b62690860414dd127f567be4f1f3208 uses the active prefix for path selection. Its separate forAllStringReferences counts the four string-valued tags through the complete physical section when deciding whether to overwrite an old spelling. It also scans symbol and eligible version sections. The caller and helper address distinct observations. [Path selection](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1841) · [Reference count](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1913) · [Physical row scan](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2917)

## Original-file controls

The actual command requests forced `$ORIGIN/libs` on the Git-pinned 71,420-byte MIPS executable. Its .dynamic starts at 540 and consists of 34 rows. Row 28 is the original first NULL and the path index is 205. Moving only a test field between rows 28 and 29 distinguishes active unsupported consumers from dormant data. Setting byte 0x7d8 to one makes the established growth placement unavailable. The runner records the requested spelling, spelling at the original index, full physical suffix, emitted digest and fresh guest. [Commands and outcomes](record.json)

- With the gap occupied, a dormant unknown tag permits fitting. Both a zero operand and a literal numeric value of 205 give byte-identical outputs to upstream. Only the twelve bytes at file positions 1277 through 1288 change. The selected role, version, symbol, object and relocation readers agree with the request and both emitted guests return 46. Moving the unknown tag into the active prefix still causes a refusal on the Lean profile.
- With a free gap, the earlier Lean editor already succeeds on a dormant unknown. It grows the pool and changes the spelling at the old index to empty. The new fitting file keeps the pool geometry and contains the new path at index 205, matching upstream bytes. Both layouts run. This changes an earlier successful output.
- With a physical string reference into the old spelling, the proposed stationary writer still declines fitting. With the gap occupied it leaves the destination sentinel intact. Upstream emits a 136,956-byte allocation and retains `/nonexistent` at 205. With free space the existing Lean growth route still accepts the dormant NEEDED alias and loses that spelling. This inherited allocation discrepancy remains separately visible. A dormant NEEDED to an independent spelling permits fitting.

The comparison executes 12 source cases on the old native, pinned C++ and literal new Patchelf.Main through the Lean VM. All original guests and every accepted output are executed with the pinned MIPS glibc and QEMU. The old and new source profiles, two different successful output layouts, and failed publication remain separately recorded. [Compiler and tool bindings](vm-bindings.json.gz)

## Replay

Build the selected revision and its pinned Cli dependency with Lean 4.29.1. Pass an ordinary editor executable to `--candidate`; the exact recorded run used `lean --load-dynlib=POSIX.so --run Public.lean` with the project/CLI library directories in LEAN_PATH, and POSIX.so compiled from the same source's `lean/ffi/posix.c`. Public.lean imports the production Main without redefining it. All flags and path operands in this matrix are ASCII. The fresh reader is `lean --run Observed.lean` on the same libraries.

```sh
python3 run.py --repo "$REPO" --baseline "$PARENT" --candidate "$EDITOR" \
  --upstream "$CPP" --qemu "$QEMU_MIPSEL" --sysroot "$SYSROOT" \
  --reader "$OBSERVED" --out "$REPORT"
```

The source and both providers come from the existing Git fixture 471decca. The bytecode build reused 48 transitive-source-identical parent oleans, each verified against the 35e6 native ledger, and rebuilt 59 modules including Main. The packet establishes no new standalone native link or broad suite for this cut. The independent source-only qualification of the exact public producer is a separate proof task.
