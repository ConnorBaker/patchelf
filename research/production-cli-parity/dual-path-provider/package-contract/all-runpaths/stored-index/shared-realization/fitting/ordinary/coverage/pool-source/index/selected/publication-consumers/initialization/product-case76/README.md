# Preserve relocated startup and shutdown calls during ordinary RPATH growth

Normal test-only commit `411ec78a6eaafdc8131a08b523d169c2e398a0e3` is a child of product `599b3eb9f`. The local suite glob discovers case 76. Its six shell lines, 105 Python lines and 2,728 bytes of compressed ELF fixtures cover three real loading contexts for one DSO. [Product test patch](case76.patch.gz)

The test selects a separately stored reversed or equivalent initializer array on the original default layout. A third, stripped original places its initializer array immediately after the program headers. Each edit uses an initially absent, distinct destination and the ordinary FORCE command with a 264-byte request. Every file is reopened. The portable check walks its own PT_DYNAMIC and LOADs, selects DT_RPATH and reads direct function offsets and the RELATIVE writes that supply each array cell. Initializer cells are consumed in forward order, finalizer cells in reverse. The original fixture has local callbacks and one relative relocation per selected cell. This check allows different array addresses and relocation destinations; it retains the load-bias-relative function offsets of this fixture. On AArch64 Linux/glibc a child process actually opens the DSO, reads its initialized state, arms a caller-owned integer and closes the DSO before reporting the final value. [C definitions](../consumer.c) · [Early layout](../early.ld) · [GCC and GNU ld recipe](../replay.py)

| Original array | Selected 599b open, close | Pinned upstream open, close |
| --- | --- | --- |
| Reversed alternative | 121, 212 | 112, 212 |
| Equivalent alternative | 112, 212 | 112, 212 |
| Early array, GNU ld -s | 112, 212 | SIGSEGV |

Both executables successfully wrote the requested path on all three inputs. A fresh invocation of each editor printed it. Upstream's reversed output called the original named section's order. The stripped output selected a callback cell without a load-bias-relative relocation. The mandatory product case failed at its static ordered-call comparison on the reversed upstream result, before loading that result. A separate isolated process exercised each upstream result, including the stripped crash, with core dumps disabled. [Six ordinary outputs, static calls and native outcomes](results.json)

Run `PATCHELF_BIN=/absolute/editor sh lean/tests/cases/76-cli-rpath-init-calls.sh` at the test commit. Recreate its two bundled inputs using the parent recipe's `fixture(work)` and `fixture(work, True, True)` on the recorded AArch64 GNU toolchain, then compress with gzip -n -9. No compiler or installed package is required by the normal test.
