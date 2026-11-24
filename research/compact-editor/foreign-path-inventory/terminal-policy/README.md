# A missing search path with an observed debugger slot

On a GNU AArch64 glibc package, ordinary `--set-rpath '$ORIGIN/providers'` succeeds while a linked object continues reading the debugger pointer at its original address. The input has a versioned import, two NEEDED rows, no stored spelling of the requested path, a NULL with operand 133 and an inactive next row containing (77,99). Without a provider override the original exits 127. With the provider supplied it prints `37 1`. The selected editor at `1dd9b310f` refuses the SET. The candidate’s emitted package prints `37 1` using its own path and exits 127 after withdrawal. The first number comes from `supply@VERSION_1`; the second comes from reading the linked DEBUG word. [Package and independent readings](package.py) · [Digests and outcomes](results.json)

| Original subscriber or ownership | Selected editor | Terminal candidate |
|---|---|---|
| Old DEBUG operand | Refusal | New path before NULL; 37 1 |
| Old NULL operand | Refusal | Refusal; destination sentinel survives |
| Unused word after both slots | Head insertion; 37 0 | Head insertion; 37 0 |
| Old DEBUG operand and a trailing POSFLAG_1 | Refusal | Refusal; flag retains its original successor |

The replay checks ordered NEEDED spellings, GNU version requirements, fresh RUNPATH, every retained numeric entry except the string-pool location and length, and the original NULL operand. Bare SET and the invocation printing RPATH and NEEDED emit identical files. The latter prints the empty original path and, on success, the two NEEDED lines. Pathless ADD and forced RPATH also resolve the real dependency. [Assertions](package.py)

## Construction and proof scope

The existing writer takes an insertion ordinal. At the head it copies the original active rows. At the old terminator it writes the requested row followed by the original terminal cell. Both use the same pool interning, capacity, directory, startup-effect, writable-page and retained-byte checks. The emitted named/program site is elected again and its actual stopped sequence is checked against the staged numeric reading and original terminal value. The named reader checks all original roles and the retained numeric operands. A positional flag immediately before the proposed cut excludes that placement. The conservative relative-tag refusal still applies. [Implementation](terminal.patch)

The public setter tries the existing head realization first. On refusal it tries the terminal realization and preserves the original diagnostic if both fail. It can repeat source interpretation and pool placement on that path. The theorem `insertPath_reads` binds the chosen output to insertion of exactly the requested name among the original dynamic rows, retaining the ordering of the symbol, version and NEEDED readings. The original head-only clients retain their head-order theorem. The resolver computations agree for these two orders on pathless inputs even with effectful directory and file probes. Source qualification for the numeric write alone does not cover pool placement, ownership or public file effects. [Public law](terminal.patch) · [Resolver equivalence and counterexample](../active-storage/ResolverOrder.lean)

## PowerPC compound command

The terminal patch alone retains the selected editor’s PPC relocation admission. Separately adding the 37-line secure-PLT reader to the original editor admits the ordinary official PPC program but refuses three registered two-byte guests. Combining it with terminal insertion publishes all four compound interpreter and RUNPATH edits. The official program prints `Hello world`. Each registered guest prints bytes 00 40 before and after editing in lazy and eager binding. Its first byte subscribes to the PT_PHDR file-offset field, the RX LOAD size field or the adjacent byte. Its second subscribes to the post-startup DEBUG pointer. Fresh public reads report the requested interpreter and RUNPATH and the original libc dependency. Removing the only provider makes each output exit 127. Original-value prints emit identical edited files. Other linked-header readers and PPC32 PLT profiles have separate constraints. [PPC comparison](powerpc.py) · [Secure-PLT coverage](../../armhf-interpreter-prefix/joint-placement/powerpc/current/README.md) · [Original observers](../active-storage/terminal_eof.py)

| Matched physical Lean lines | Selected | Terminal | PPC reader | Combined |
|---|---:|---:|---:|---:|
| Ordinary command | 3,234 | 3,268 | 3,271 | 3,305 |
| Command and prior maintained proof set | 3,993 | 4,027 | 4,030 | 4,064 |

The new public success theorem is included. The 353-line existing DYNAMIC source proof requires two changed simplification lines. All five external file/ordinal proof clients compile unchanged on the terminal candidate. A joint fresh kernel check passed for the two cache laws, changed NODEFLIB publication, original-interpreter print order, the selected version halfword and the new missing-path success theorem. Each reported `propext`, `Classical.choice` and `Quot.sound`. All four products have 66 C and 16 Lake lines. Independent terminal numeric source-proof research lies outside these matched costs. [Exact product and patch digests](results.json) · [Prior scope](../../../current-plan.json)

To reproduce, export the `editor` directory from `1dd9b310f4dea7cbfd5add344ca2754d6a0d37f0` to a temporary directory and build its `patchelf` Lake target with Lean 4.36.0-rc2. Save the binary, apply `terminal.patch` with `patch -p1` from the directory containing `editor`, then build `patchelf Editor.DynamicPrefixProof`. Use `file_laws(stage, work, True)` and its pinned Batteries dependency to reconstruct the external clients. For the PPC comparison, apply the secure patch separately to the original and terminal sources. [File-client compiler](../../raw-provider/component-split/replay.py) · [PPC patch](../../armhf-interpreter-prefix/joint-placement/powerpc/current/secure.patch)

```sh
python3 package.py /path/to/selected /path/to/terminal
python3 powerpc.py /path/to/ppc-only /path/to/combined /path/to/qemu-ppc /path/to/ld.so.1 /path/to/libc.so.6
```
