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
