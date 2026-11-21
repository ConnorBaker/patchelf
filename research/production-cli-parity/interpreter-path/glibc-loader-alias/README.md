# Which pathname identifies the process interpreter?

On Linux v6.12, the kernel opens the pathname at the file offset of the first PT_INTERP. It checks the declared size and trailing NUL. glibc 2.39 also reads the program headers to identify the loader in the running process. It records the string at the main image’s load bias plus PT_INTERP.p_vaddr as a name for resolving later references to the already-loaded object. [Kernel file read and open](https://github.com/torvalds/linux/blob/v6.12/fs/binfmt_elf.c#L813-L839) · [glibc’s mapped-name registration](https://github.com/bminor/glibc/blob/glibc-2.39/elf/rtld.c#L1069-L1079)

Both test executables have the same requested pathname B in the named .interp section and at the kernel-selected file offset. Both actually start with B. A names an absent file throughout, and each process unlinks B before asking which names identify an already-loaded library. The two equal-length names are private to the temporary directory.

| Mapped pathname at PT_INTERP.p_vaddr | dlopen(A, RTLD_NOLOAD) | dlopen(B, RTLD_NOLOAD) |
|---|---|---|
| B | absent | loaded |
| A | loaded | absent |

The second file stores B at the end of the file and keeps A at the mapped virtual address. Checking the section, the kernel pathname and even successful startup would accept both outputs. Only the first satisfies the glibc loader-name observation for B. Distinct file offsets could still encode the same mapped and file strings. The required agreement concerns the pathname each role reads. These results come from a generated AArch64 Linux executable and the host glibc 2.39. They establish an interpreter-design control independently of the MIPS path-growth results. [Probe](lookup.c) · [Exact host results](results.json)

Run `python3 replay.py` on a little-endian ELF64 glibc Linux host with a C compiler. It obtains the actual loader from a system-linked control, creates the two private programs and removes the fixture directory. [Generator and independent ELF readers](replay.py)

## Actual fitting command

The normal native setter at `f1764a1f` can introduce this disagreement from a source where all three names agree. The test links a second copy of A into read-only data and points the original PT_INTERP virtual address there. Linux and glibc both use A before the edit. Replacing it with equal-length B succeeds, the section and kernel file read yield B, and the executable starts with only B installed. After unlinking B, glibc finds A and cannot find B. The existing fitting fast path writes one copy and verifies two file reads. The allocation path introduced in this revision has a separate mapped read. Run `python3 -B fitting.py /path/to/patchelf` on ELF64 little-endian glibc Linux with cc and nm. [Reproducer](fitting.py) · [Native result](fitting-f176.json)

The pinned upstream C++ executable on the same construction succeeds, maps B, and registers B alone after the edit. This makes the fitting case an observed upstream parity difference as well as a loader observation. [Matched upstream result](fitting-upstream.json)

The integrated Lean native executable at `b53bb498` also registered B alone on this test. The change repaired the glibc observation at the same normal fitting entry point that previously returned a stale alias. [Integrated native result](fitting-b53.json)

## Empty and zero-fill-only LOADs on a runnable main

An extra LOAD with file offset 1 and virtual address 0x30000 had no file-backed bytes. With memory size zero and again with memory size one, the host AArch64 program started and registered the original loader. Upstream SET changed both the kernel name and the registered name in both cases. Joined Lean b53 refused both, including an incorrect prediction that the kernel would reject the one-byte case. In this fixture the added LOAD is last and its address is disjoint from the interpreter and program table. In upstream's empty-note fixture the added LOAD starts at virtual address zero. Linux v6.12 calls the file mapper only for positive file size and handles additional memory separately. Other code still uses LOAD entries for image bounds, address placement and program-header discovery. These local results distinguish execution on the tested host from a supported input condition for an editor. [Kernel mapping](https://github.com/torvalds/linux/blob/v6.12/fs/binfmt_elf.c#L374-L416) · [Program-header selection](https://github.com/torvalds/linux/blob/v6.12/fs/binfmt_elf.c#L1111-L1119) · [Reproducer](empty_load.py) · [Paired native readings](empty-load-b53.json)

Opening a shared library exercises a different loader entry point from starting a program. With the same disjoint empty LOAD made congruent, glibc opened the library and its function returned 42. Changing only its file offset from zero to one made glibc reject it, both with zero and one byte of memory. Its object mapper checks address/offset congruence while enumerating the LOADs. This is why the correction applies only to the Linux main-program page interpretation. Run `python3 -B empty_load.py --dso` to repeat the three cases. [glibc 2.39 object mapper](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-load.c#L1049-L1067) · [Actual shared-library results](empty-load-dso.json)

On the corrective native `1f7b21e5`, the disjoint empty main-program LOAD now admits the edit and glibc registers B alone. The BSS-only case continues to refuse at the editor’s congruence test and retains the existing destination. The independent two-name fitting case also registers B alone. [Corrective empty/BSS comparison](empty-load-1f7.json) · [Corrective fitting readback](fitting-1f7.json)
