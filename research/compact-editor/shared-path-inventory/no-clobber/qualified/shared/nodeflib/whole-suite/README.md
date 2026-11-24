# Keeping original sections during versioned dependency and flag edits

An independent archive build of `1f43e6e48e1989841f9ccbb8baa2ff132c3d0ff2` with Lean 4.36.0-rc2 produced SHA-256 `7191196aa27d03d6558fcc61a92210c07d164ac556e6dd1fb9421fe26c1d33f1`. The previous product was `49fcd39bf`, binary `0b18c723`. The two products and upstream C++ `2b4b49d36` used freshly restored copies of one upstream fixture kit. [Commands, input hashes and individual tests](../../../../../../../../editor/tests/upstream-suite.json) · [Native observations, source digests and package traces](result.json.gz)

| Live check | Result |
|---|---|
| Automake, 75 entries, seed 2085591 | C++ 65 pass, 0 fail, 10 skip. Each Lean product 63 pass, 2 fail, 10 skip. Every named verdict and first diagnostic matched between the Lean releases. The two failures remain the invalid-input diagnostic and the shared-RPATH physical string count. |
| Upstream property generator on identical inputs | All 147 requests agreed between Lean binaries on status, stdout, stderr, file mode and complete output bytes. Each set of 97 successful edit processes printed 42. The four prior stored refusal controls across two original inputs retained their destinations on both Lean products. |
| Maintained comparison | 596 Lean commands, 358 C++ commands, 236 readelf calls, 10 Nix NAR scans and 98 QEMU guest invocations. These include 33 i386, 29 ARMhf, 20 ARM big-endian and 16 AArch64 big-endian invocations. |
| Installed package copies | Nix Hello and Conda zstd ran before and after growing an existing flagged RUNPATH and moving the package. Short and long interpreter edits preserved the expected NAR sets and command output. Edited libzstd reported 10507 and round-tripped 15,000 bytes. |

On the versioned GNU executable, changing SONAME and RUNPATH together with flagged REPLACE_NEEDED preserved the complete old string pool. The moved executable selected the new provider and returned 29; withdrawing it gave exit 127. On seven layouts the old and new NEEDED operands, the independently read version filename, repeated mappings and the actual provider were checked. A subscriber to the changed version field refused before publication. Moving that subscriber four bytes away admitted the edit. In a separate executable, the flagged replacement and NODEFLIB together changed the private provider’s result from 11 to 29 and suppressed the system fallback. With two FLAGS_1 rows the editor refused when the loader’s last row would still permit the fallback. A real AArch64 reader of the changed operand byte also caused a refusal and kept its destination. The big-endian GNU inputs establish opposing numeric encodings by direct file reads. The available big-endian guests provide no glibc system/default-directory search measurement. [Seven package layouts](../../needed/check.py) · [Consumer and composition controls](../../needed/controls.py) · [NODEFLIB and actual search](../check.py) · [SONAME and withdrawal](../../soname/check.py)

For all 16 upstream prebuilt originals, the source hash, original and fresh interpreter reads, standalone edit status and output hash, actual compound command and complete emitted hash matched the previous release. The PIE PowerPC script uses the default page size; the other compound scripts request 4096. This makes earlier specialized guest evidence applicable for those identical files under the recorded loaders. The separate Alpha, IA64, MIPS, SH4, SPARC and PowerPC loader runs and their generated package controls remain historical. The current run did not reacquire those sysroots. [Earlier live cross-loader observations](../../../../../../foreign-path-inventory/classic-ppc/whole-suite/README.md) · [Current per-file digests](result.json.gz)

The package checks can be repeated from the repository root using the three by-value binaries named in the receipt.

```sh
P=research/compact-editor/shared-path-inventory/no-clobber/qualified/shared
python3 -B "$P/needed/check.py" "$CPP" "$NEW"
python3 -B "$P/needed/controls.py" "$CPP" "$PREVIOUS" "$NEW"
python3 -B "$P/nodeflib/check.py" "$CPP" "$NEW"
python3 -B "$P/soname/check.py" "$CPP" "$NEW" "$PREVIOUS"
python3 -B "$P/../installed.py" "$PWD" "$CPP" "$NEW"
python3 -B "$P/../interpreter.py" "$PWD" "$CPP" "$NEW"
```
