# Which extent does the first RUNPATH proof determine?

The selected singleton fixes a numerical property of its representation. If the original pool fits in the file and there is exactly one original DT_STRSZ row, every published singleton reopens with DT_STRSZ equal to the distance from the new pool origin to the end of the chosen LOAD. Its ordered PT_INTERP entries, including their original file extents and virtual addresses, survive unchanged. The Lean proof uses the actual reopened DYNAMIC rows, the positive original LOAD and its growth proof. Batteries exposes the existing tag-projection lemma for this audit. The production program has no additional dependency. [Checked original-source law](CopiedPoolSource.lean) · [Selected publication](../../../../theory/ElfTheory/FirstPathPublication.lean) · [LOAD offer](../../../../theory/ElfTheory/ExtendedLoad.lean)

On the stock MIPSel original, the new string table begins at 8,202 and has 160 bytes. The singleton LOAD ends at 8,362. The earlier compound realizes the same DT_STRSZ, places the 27-byte terminated interpreter immediately after the pool, and ends the LOAD at 8,389. Both files reopen. Thus the singleton equation would exclude a genuine requested interpreter change even with the correct dynamic table. The dynamic and section readers need the actual pool length. An allocator choosing adjacent windows also needs the length through the last required mapped wire, including any preceding program directory. The kernel's nominal interpreter extent may continue into padding or the retained tail up to its separately required final NUL. The registered-name reader can use different origins in different page worlds. [Original and compound program probes](CopiedPoolSource.lean) · [Earlier constructor](ElfPairExtent.lean) · [Mapped spelling bounds](registered-name/README.md)

The copied-pool alternative uses a different source resource. It writes the interpreter into the original pool after publishing a fresh copy for the three dynamic string routes. The LOAD can still end at the end of the new pool. A program transfer changes only entries of PT_INTERP kind. Consequently it preserves the ordered eligible LOAD entries and the effective page owner. Lean's array filtering laws carry the singleton's original virtual-address subscriber proof through the changed program table. The generalized page-owner and two file-reading theorems add 23 lines and 1,011 bytes over their original 26-line block. Those lines belong to the trial library. At the library and ordinary-command revision priced here, the trial reaches 7,376 lines / 390,260 bytes and maintains 7,971 / 424,086 including proofs. The selected release reaches 7,041 / 373,024 and maintains 7,764 / 413,690. The two independent audit modules add 115 lines / 6,927 bytes outside either program closure. [Integrated patch](copied-pool.patch) · [Whole-program comparison](copied-pool.md)

## Same originals and independent subscribers

On all 16 upstream `tests/no-rpath-prebuild/no-rpath-*` originals, the selected EOF singleton `FirstPath.choose?` admits amd64, hurd-i386, i386, kfreebsd-amd64, kfreebsd-i386, mips and mipsel for `/foo:/bar:/xxxxxxxxxxxxxxx`. The earlier adjacent compound with the additionally requested `/lib/ld-linux-aarch64.so.1` admits mips and mipsel. These are results of the two named library constructors. Ordinary argv, printing and fallback have their own measurements. An original subscriber at VA `0x400288` reads the low byte of the first stop tag on MIPSel. Adding it to the singleton excludes the change. Registering only the adjacent byte admits it. The earlier compound changes file byte 648 from zero to 29 and keeps byte 649 at zero. Its original API had no corresponding explicit subscriber argument. [Direct calls](CopiedPoolSource.lean) · [Ordinary paired entry](paired-entry.md)

The original MIPSel string pool covers 133 bytes at file offset 936 and VA `0x4003a8`. There are 107 ways to place the requested 27-byte wire wholly within it. None already contains that wire. The existing declared-object experiment assigns the full 133-byte range to a local STT_OBJECT. On that file the original O32 object reader enrolls the full area for each of the 107 candidate write intervals. A preserved full byte sequence preserves every bounded extract. A constructor confined to those intervals must therefore refuse this request. [Exact source and repeated object election](CopiedPoolBoundary.lean) · [Original object declaration](interpreter-after-pool.py) · [Bounded-extract law](copied-pool.md)

| Original and extra original VA read | Computed old-pool index | File size |
|---|---:|---:|
| Unmodified MIPSel, none | 0 | 8,948 |
| Same ELF, first byte of the original pool | 1 | 8,948 |
| Same ELF, all original pool bytes | Refused | — |
| Declared full-pool object, none | Refused | — |
| Declared full-pool object, first byte or full pool | Refused | — |

The selected path singleton succeeds on the full-object original and retains every old pool byte. Its target-dependent held list omits that pool because it writes elsewhere. The earlier adjacent compound on the same source also retains all 133 bytes, emits 8,975 bytes, opens the requested interpreter through all three readers and runs `Hello world` with the MIPSel loader and libc under QEMU. Its SHA-256 is `f680926ffa3351bfc63e3716466c0530cb0bbc77e629d6ee3375ebc23a2e8aaa`. On ordinary stock, repeating the same combined SET on the 8,948-byte copied-pool output exits 1. Repeating it on the 8,975-byte full-object adjacent output also exits 1. Both already have RUNPATH. The copied-pool constructor's original first-path election therefore declines before considering interpreter storage. A successful subsequent upstream dependency rename exercises a different continuation. [Source and winner checks](CopiedPoolBoundary.lean) · [Command and guest replay](copied-pool-guest.py)

For an exact singleton specialization, keeping a candidate that succeeded somewhere in an ordered search is insufficient. A new first candidate can also displace an old winner. In particular, the selected singleton requires the retained tail to be aligned immediately after the pool. The earlier compound may insert padding before that tail. Unchanged mode also has its own full NOTE interpretation, including both parsed and opaque carriers, an architecture-specific choice of startup subscriber reader, and an Addition-first public dispatch. A positive interpreter role may change the elected program and section records, even when registered bytes at original virtual subscribers remain intact. [Selected input gates and search](../../../../theory/ElfTheory/FirstPath.lean) · [Complete NOTE state](../../../../editor/Editor/ResolutionView.lean) · [Earlier padding search](ElfPairExtent.lean)

## Reproduction

The first probe uses selected libraries from `61bba2915`, the archived adjacent constructor, Lean 4.36.0-rc2 and Batteries. The second uses the separately built copied-pool trial. Supply its package root in `trial` following the ordinary build instructions. Both probes are independent audit sources outside the program import closures. [Trial build](copied-pool.md) · [Source proof and cohort](CopiedPoolSource.lean) · [Search and continuation](CopiedPoolBoundary.lean)

```sh
repo=$PWD
case_dir=$repo/research/compact-editor/armhf-interpreter-prefix/joint-placement
stock=$repo/tests/no-rpath-prebuild/no-rpath-mipsel
batteries=$HOME/Packages/mathlib4/.lake/packages/batteries/.lake/build/lib/lean
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp "$case_dir/ElfPairExtent.lean" "$work/"
cd "$work"
export LEAN_PATH="$work:$repo/theory/.lake/build/lib/lean:$repo/editor/.lake/build/lib/lean:$batteries"
lean -DwarningAsError=true -o ElfPairExtent.olean ElfPairExtent.lean
lean -DwarningAsError=true --run "$case_dir/CopiedPoolSource.lean" "$repo"/tests/no-rpath-prebuild/no-rpath-*
python3 -B - "$case_dir" "$stock" "$work/full" <<'PYTHON'
import runpy, sys
from pathlib import Path
directory, source, dest = map(Path, sys.argv[1:])
runpy.run_path(str(directory / "interpreter-after-pool.py"))["declared_object"](source, dest, 936, 133)
PYTHON
lean -DwarningAsError=true --run "$case_dir/CopiedPoolSource.lean" --old-pair "$work/full" "$work/earlier"
export LEAN_PATH="$trial/theory/.lake/build/lib/lean:$trial/editor/.lake/build/lib/lean"
lean -DwarningAsError=true --run "$case_dir/CopiedPoolBoundary.lean" "$stock" "$work/full" "$work/earlier"
```
