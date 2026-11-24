# When the old interpreter is still a Nix reference

The original AArch64 GNU executable has no RPATH or RUNPATH. Its only occurrence of the eligible Nix store hash is in PT_INTERP, the genuine glibc 2.42-67 loader. With its private provider available the program prints 37. The compound command sets the interpreter to a private copy of that same loader and the RUNPATH to `$ORIGIN/lib`. All four outputs ran after moving the executable and library directory together. Withdrawing the provider gave exit 127. Withdrawing the new loader gave ENOENT. The scanner examined each ELF’s NAR with the original loader-store name and an absent name as its eligible set. This measures references from the executable, not the transitive closure of the complete package. [Actual files, SHA-256 and process outcomes](result.json) · [Nix NAR scanner](https://github.com/ConnorBaker/nix/blob/24282d2bea08a0e19935f52e25795fa87ad263fa/src/libstore/path-references.cc)

| Output | Original store hash found on ordinary executable | Second executable prints its original 32-byte object | Store hash found on second executable |
|---|---|---|---|
| Upstream C++ at 2b4b49d | No | No, it prints 32 zero bytes | No |
| Selected Lean at d6a76f2b0 | No | Yes | Yes |
| Proposed unchanged-offset EOF layout | Yes | Yes | Yes |
| Proposed translated prefix | Yes | Yes | Yes |

The second original declares an absolute ELF object covering all 32 hash bytes. Its main function prints that object after calling the provider. The executable’s actual output and the NAR scanner distinguish a required reference from a stale spelling even though the new interpreter and active RUNPATH read correctly in every case. Moving the file changes the physical location of the hash on the translated layout while keeping its original virtual address. Both proposed layouts preserve a dead reference on the ordinary executable. Clearing the old spelling unconditionally would change the second program. [Subscriber](watch.c) · [Ordinary consumer](app.c) · [EOF realization](../terminal_eof.py) · [Prefix realization](../replay.py)

The two LOADs of each original are page-separated up to 64 KiB, and the executable segment starts at file offset zero and VA 0x400000. Both proposals return an image on these originals. Page-world read comparisons cover the modeled sizes. Native process observations were made on a 4 KiB AArch64 host. Run `python3 -B check.py UPSTREAM SELECTED SCANNER` with the recorded Nix glibc present. [Reproducer](check.py) · [Independent scanner build instructions](../../../../../editor/README.md)
