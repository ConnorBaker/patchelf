# Object retention for the growing MIPS path setter

`Fields.Objects.original` starts with the original file, the allocator's planned move and assignments, and its established `Profile` and `Geometry`. It returns the actual original `mipsPathObjects` observation and proves that every successful `p.emit` has that same observation. `Fields.Objects.check` then discharges the literal Boolean guard in `setClassPath`. The later debug repair requires its own transport or identity proof when composing this result.

The qualifier evaluates the production source object locations once and checks the ordered planned locations against their physical translation. Identity includes symbol table and row ordinals, virtual address and size. Scalar backing proves that re-reading the fresh section and symbol tables selects those locations. For each selected file window, the qualifier checks the original versus scrubbed source bytes and the effect of intersecting assignments. For each page size, it checks the original and planned page origin of the object's initialized memory. These checks derive payload equality at both ends. Large wholly zero objects use the production compact zero representation before any byte extraction. The observer here selects its symbols through section tables. A separately mapped DT_SYMTAB may select other symbols.

These are sufficient conditions for this placement. A file window straddling the insertion, a non-contiguous initialized window, an intersection with the final copied pool, or two successive writes that change and then restore a selected byte can fail the qualifier even where final bytes agree. Equal-value scalar overlaps are admitted. The original and final object vectors are never compared by the qualifier.

## Eight actual inputs

Both baseline executable inputs select five objects in each of five page worlds, including a 16,777,216-byte BSS object. They exercise insertion advances of 0 and 65,536 bytes. Four controls change only the existing static symbol at ordinal 53 to select one initialized byte. At file offset 556 the setter writes the unchanged tag value 15. Both source qualifiers and both setters succeed. At the adjacent offset 560 the setter changes the string index from 205 to 218. Both source qualifiers reject the file-byte resource, and both setters reject the changed initial object. Two prepared DSO inputs admit a real prior string scrub and retain three objects in each world. All eight cases run the actual pure setter and check the returned bytes or diagnostic. The test driver also compares the raw growth and post-debug bytes. [Exact ordered observations](observations.txt)

## Scope and replay

Six research modules cost 434 physical lines. The 38-line driver brings the total to 472. The scalar reader factoring adapts the original ObjectInterpreter/ObjectSupport comparison at Git revision 8423597be. No production file changes. The complete ObjectSource import graph contains 73 modules and 21,224 physical lines. The production ClassPathSlot graph contains 53 and 19,556 respectively. The driver graph contains 74 and 21,262. These figures charge shared modules once per root. They do not measure a complete ordinary-command proof. [Exact source and compiler facet hashes](bindings.json)

With the recorded field-image and page-worlds import parents, run from this directory:

```sh
python3 replay.py /path/to/lean-sdk /path/to/page-worlds /path/to/field-image/finish /path/to/field-image/election /path/to/field-image /path/to/field-image/impl /path/to/field-image/base
```

Replay checks the imported artifacts, recompiles seven local modules, checks both kernel roots, reconstructs the controls from pinned Git inputs, and asserts the eight recorded observations. It creates and removes its own temporary directory. The controls exercise Lean 4.29.1 and do not require a native rebuild.
