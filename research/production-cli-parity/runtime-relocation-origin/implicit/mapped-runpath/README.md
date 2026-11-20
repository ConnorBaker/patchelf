# One RUNPATH, two independently selected byte strings

An i386 PIE calls `choice()` through its actual PLT. Its two private providers return 35 and 88. The source RUNPATH is `$ORIGIN/a`. Changing it to `$ORIGIN/b` should select the second provider. A later one-byte LOAD in the shadow fixture exposes another physical page at the virtual address used by DT_STRTAB. The nominal LOADs of the two pool readers are disjoint. The recorded tests use QEMU user mode and the Debian i386 dynamic loader. [Build the fixtures](generate.py) · [Guest program](app.s) · [Providers](choice.s) · [Underlying Linux page interpretation](../README.md).

The production CLI at `d748161` succeeds and reports the requested path on both files. The ordinary PIE returns 88. The shadow PIE still returns 35. Changing just byte 20509 in the shadow file to the new spelling switches the actual provider to 88. Subsequently restoring just byte 4125 in the section-selected string to its original value makes both Lean and the upstream CLI print the original path, while execution continues to return 88. This separates an upstream-compatible section query from the additional process observation needed for safe runtime path editing. [Reproducible comparisons and immutable tool hashes](d748161.json) · [Public runner](replay.py).

Run the fixture builder with i686 GNU binutils, and the comparison with a real i386 sysroot. The generated providers live beside each tested executable so both `$ORIGIN` expansions are independent of the ambient search path.

```sh
python3 generate.py --as "$I386_AS" --ld "$I386_LD" --host-libs "$BINUTILS_HOST_LIBS" --out fixture
python3 replay.py --writer "$LEAN_PATCHELF" --cpp "$UPSTREAM_PATCHELF" --qemu "$QEMU_I386" \
  --guest "$I386_SYSROOT" --fixtures fixture --out defect --expect defect
```

## Page-elected realization

Production comparison `94732b57` separately reads each elected i386 PHT, the active PT_DYNAMIC rows and the mapped string pool. The active LOADs originate in the file table, while Linux main-executable and glibc-opened-object interpretations can consume different mapped PHTs. Their results must meet the consumer's common expectation. A layout that maps two physical copies of the same spelling can use a stored reference or change the two elected string windows under ownership checks. On this two-provider fixture the actual repaired CLI yields 88 on both files. The direct source-reverse build checked 4,662 original dependency bindings against the established d748161 parent. Later independent DYNAMIC index origins require a further placement choice. [Exact production comparison](94732b57.json) · [Compiler bindings](bind947.json) · [Independent index and alias controls](../../../runpath-runtime-refinement/shadow-string-support/README.md).

The i386 reader only models the 4 KiB Linux page world. The linked-section query stays section-based. The eight independently mutable DYNAMIC index/source cases, broader NEEDED operations, cache restoration and public no-op qualification have separate source-bound evidence.

[Mode and index assignment at independently elected origins](assignments/README.md) records the next production comparison and its implicated relocation operands.
