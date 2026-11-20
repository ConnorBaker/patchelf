# Application byte watches on stripped AArch64 DSOs

The same request sets RUNPATH to `$ORIGIN/new` on two GNU-linked DSOs. In the pool fixture, `read_hash(i)` executes an indexed byte load starting at virtual address 466. In the independent fixture it starts at 564. A separate original RUNPATH occurrence begins its 32-byte Nix hash at 466 in both files. These addresses are offsets in the ELF virtual address space. The exported code starts at 552.

| Pool watch | Native return values at indices 0–31 | Nix finds the old reference |
| --- | --- | --- |
| Empty | NUL followed by 31 X bytes | No |
| First byte | Original first byte followed by 31 X bytes | No |
| Last 31 bytes | X followed by 31 original bytes | No |
| All 32 bytes | All original bytes | Yes |
| Accessor code and all 32 bytes | All original bytes | Yes |

In the independent fixture the separate copy keeps the Nix reference under every successful request. Watching the accessor bytes alone lets the old RUNPATH occurrence change. Watching both virtual intervals retains both copies. Every admitted edit returns the requested live path and ordinary printed text. [All 17 request classifications and output hashes](result.json).

Run on native AArch64 Linux with GNU as/ld/nm, glibc, the compiled Nix reference scanner, an ordinary printer, and Lean 4.29.1. Set LEAN_PATH to the compiled application-watch, production and Cli library directories. WATCH_MAIN names the selected WatchMain.lean file. The research command accepts `FILE OUTPUT TEXT [VA,LENGTH ...]`, with unsigned decimal addresses and lengths. The scanner build is documented in [the Nix reference scanner packet](../../scanner/README.md).

```sh
mkdir -p "$WORK"
python3 link.py "$WORK/sources" /nix/store/wqgd8pbgnxrvjqhrywaqfvm0n4l08kp7-nix-pgo-2.36.0pre20261113_602cd88-with-tarmac/path
python3 matrix.py "$LEAN" "$WATCH_MAIN" "$WORK/sources" "$NIX_SCANNER" "$PRINTER" "$WORK/test1"
python3 validate.py "$WORK"
```

The source construction uses DT_RUNPATH and the length of `/nix/store/` to link a hidden symbol into the pool. Both final sources match the 3bc1e03b reference bytes. The test locates the public read_hash symbol, decodes its linked ADR, LDRB and RET, and confirms the resulting virtual address by calling it for all 32 indices in a newly opened object. Each target is loaded in separate RTLD_LAZY and RTLD_NOW processes. The reports include actual search paths read through glibc's link map, the ordinary print command, and the real Nix reference scanner restricted to the registered store object.

The 17 requests admit 13 writes. For each input the unmapped request and the request retaining both the hash bytes of the old path and its DYNAMIC index are refused by the tested realization routes. Each refusal preserves a preexisting destination. Reports are written under the chosen WORK directory. The host checks mapped memory on 4 KiB pages.
