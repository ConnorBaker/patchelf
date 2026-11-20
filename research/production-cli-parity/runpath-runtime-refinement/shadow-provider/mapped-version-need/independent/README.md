# Two version requirements for one renamed dependency

In the linked section table the source names `libchoice.so` and has no `DT_VERNEED`. The mapped i386 table names the same dependency and selects one version-need record with two auxiliaries. The tested Linux executable and glibc-opened string readers share a program-table origin on this input. Only the first required version is selected by the actual call to `choice`. The second is a strong dependency-wide requirement. [Parent source generator](../compare.py) · [Complete controlled replay](versions.py)

The requested filename `VER_2` already occurs at index 31 in the linked pool and index 58 in the mapped pool. Index 58 is also the second auxiliary's version name. The source guest returns 35. Two independently built editors change the dependency indices but leave the mapped need record's filename index at 8. The guest loader then fails to find the named loaded object and exits 127. Setting that one file value to 58 in the otherwise identical output retains every auxiliary byte and lets the versioned replacement return 88. Duplicating the active dependency row in both tables preserves source guest 35; changing both filename rows and the need record returns 88. The prior editors refuse this duplicate-row operation. [Paired production and native observations](before.json.gz)

The same corrected executable, with only the replacement provider swapped, exits 1 because the second version is absent. That provider still implements `choice@@VER_1`. Making the second requirement weak changes this result to 88. Corrupting only its hash rejects a fully versioned provider. Assigning its version index to the slot used by `choice` changes the loader diagnostic to an unresolved `choice` at version `VER_2`. GNU glibc uses the filename to identify a loaded object and the auxiliary hash, spelling, flags and index to check and bind its requirements. [glibc 2.39 implementation](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-version.c#L180-L229) · [Version-index association](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-version.c#L271-L304)

Holding the first node fixed, twelve controls cross the declared auxiliary count (0, 1, 2), the first next link (0 or 16) and the provider (one or both versions). A present second link causes the provider missing the second version to fail for all three counts. A zero link makes it succeed for all three. This measures the Ubuntu glibc 2.39-0ubuntu8 loader. A stricter count/next consistency check can bound a writer's supported source profile. Three short-chain, oversized-link and outer-count inputs are recorded separately from native validity claims.

Run the parent generator to produce `count-one` (SHA-256 `7bf3b27d2a055e11924bfaa19464ce1e25d27a96c094db690d151e8463b2e38d`). With the Ubuntu i686 GNU cross tools and glibc sysroot, pass these explicit paths to the replay. Use an empty new output directory.

```sh
python3 versions.py --source COUNT_ONE --cli PATCHELF --qemu QEMU_I386 \
  --guest I386_GLIBC_SYSROOT --assembler I686_AS --linker I686_LD \
  --host-libs CROSS_COMPILER_HOST_LIB_DIR --out NEW_DIRECTORY
```

The optional `--fixed` check requires that the ordinary new filename and its two retained version requirements agree with the independent construction and that the guest returns 88.

A second direct dependency `k` keeps the original provider loaded through its own `DT_NEEDED libchoice.so` and `$ORIGIN` search path. The source returns 35 with either replacement on disk. With both versions available, the earlier editor's stale filename and the separately corrected filename both give guest 88. With a replacement missing `VER_2`, the earlier output still runs and returns 88; its version check succeeds against the original provider loaded through `k`. The correctly associated output rejects the replacement and exits 1. The two executables differ by just the version-need filename value. All six executions use an isolated package directory. [Raw linked-provider observations](transitive.json) · [glibc's loaded-object search](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-version.c#L25-L44)
