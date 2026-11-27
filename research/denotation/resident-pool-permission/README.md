# Who can release the bytes used for a dependency name?

An AArch64 package linker script reserves 128 bytes between its own output sections and supplies both endpoints as private symbols. The replay binds the permission to the SHA-256 digest of its original file and the file interval corresponding to those addresses. The package producer grants that interval. An ELF reader seeing the same unsectioned bytes would need separate evidence that a program never executes or reads them.

At candidate revision `2ca5ed6a0`, run the following in a checkout of that revision on native AArch64 with the pinned Lean toolchain on PATH.

```sh
(cd theory && lake build +ElfTheory.Addition:olean)
python3 -B research/denotation/resident-pool-permission/replay.py
```

The optional `--before /path/to/patchelf-theory` also checks the ordinary command's refusal. The linked file for the recorded replay was 67,680 bytes, with source digest `2adb93704e57f33745219a5e55b3e1cbeb6e78e7afb7f0543917267a793d7255`. Byte 756 started the granted interval. One byte beyond the executable LOAD was set to a nonzero value to rule out the older zero-filled tail placement. Neither its value nor any file offset is an application-level relocation requirement.

The ADD and first-RUNPATH candidates at that revision use the same aligned interval search, mapped origin, occupied areas, elected string-table roots and section-symbol transport. The ADD caller installs the enlarged pool and binds DT_STRTAB/DT_STRSZ before applying the existing ADD interpretation and subscriber checks on the original. Against a 46-byte grant, holding the first byte admitted the edit; holding the second refused it. With a 47-byte grant the second byte could remain held, and the selected start advanced one byte. A 45-byte grant had no solution. The relocated section symbol tracked the pool in both successful files. The original returned 31 from its provider, the edited file returned 79 from a newly added provider, and withdrawing that provider disabled only the latter.

The ordinary selected source has its previous ADD implementation. The research entry takes explicit permission. Intervals between declared sections can contain instructions reached by the application, and surviving a particular package run establishes only the observations that run exercised.

A pathless DSO with a linker-issued grant exercises a common string-table binding for both ADD and first RUNPATH. The old first NEEDED operand can veto one operation after both accept the same storage assignment. [Two-role derivation, original obligations and full comparison](two-roles/README.md)
