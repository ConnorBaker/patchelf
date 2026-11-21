# The edited Nix interpreter fails to start its installed Bash

Upstream master `2b4b49d36` successfully set the previously absent path on Nix glibc 2.44's AArch64 `ld-linux-aarch64.so.1` to RPATH `$ORIGIN/../lib`. The emitted file has the recorded corpus digest `458ea241aca78210ba25d02678a63aed42dc102b24f5482a4f5776cfb1194cd5`. Explicitly invoking that loader on the unchanged matching Nix Bash 5.3.20 produced SIGSEGV, even with the matching Nix glibc directory passed as `--library-path`. A byte-identical copy of the original loader ran the same Bash under both invocation conditions. [Input and editor bindings](../product-suite/README.md) · [Ten command outcomes](results.json)

| Launch | Interpreter selection | Outcome |
| --- | --- | --- |
| Installed Bash through normal kernel exec | Existing absolute store PT_INTERP | Bash returned 0 and computed 42 |
| Invoke copied original loader with unchanged Bash | Manual, with or without explicit matching libc directory | Bash returned 0 and reported the original copy in its process maps |
| Invoke upstream-edited loader with unchanged Bash | Manual, with or without explicit matching libc directory | SIGSEGV in both processes, empty stdout and stderr |
| Invoke original loader on a guest with one missing NEEDED | Explicit matching libc directory | Exit 127, diagnostic names the missing library |
| Same kernel-launched guest, interpreter path absent | PT_INTERP points at an unoccupied name | exec failed with ENOENT |
| Same kernel-launched guest, original / edited / restored loader deployed at one path | Kernel reads the same PT_INTERP each time | 0 / SIGSEGV / 0 |

The kernel comparison replaces the pathname inside a copy of Bash's original 84-byte PT_INTERP segment at file offset 660 and pads its remainder with NUL. The guest's complete remaining bytes, NEEDED entries, original Nix RUNPATH, command and environment stay fixed. Only the regular file installed at the chosen interpreter pathname changes between launches. Successful Bash runs report the selected filename from their own process maps. The explicit loader comparisons use the untouched installed Bash. In the separate missing-library control one same-length NEEDED spelling in another copy changes to `q0nix.so.9`. The direct process return code of −11 distinguishes the signal from an ordinary loader exit. [Fixture generation and assertions](replay.py)

The edited file's own NEEDED list is empty before and after the request, while Bash has an incoming interpreter reference to it. A package contract that promises continued startup through this interpreter must enroll the incoming execution context. Success of the editor and agreement of a path reader establish the local tag and spelling. This guest execution supplies counterevidence for treating those observations as a sufficient startup contract. The ten trials isolate the failing file and launch paths; pinpointing an internal glibc bootstrap cause requires separate evidence. [ELF program interpreter](https://gabi.xinuos.com/elf/08-dynamic.html#program-interpreter) · [Corpus agreement and refusal on 0739](../product-suite/README.md)

The replay reads the original-loader binding and expected emitted digest from the frozen 42-file corpus. It verifies all three callers and source identities through hashes and the Bash PT_INTERP, and runs guests with only PATH and LC_ALL supplied, shell startup files disabled, a ten-second timeout and zero core-file limit. Temporary loaders and guests are removed on exit. It requires AArch64 Linux, the exact Bash and glibc installation, GNU readelf, Python and the pinned upstream binary.

```sh
python3 -B replay.py --upstream UPSTREAM_2B4_EXECUTABLE --report replay.json
```
