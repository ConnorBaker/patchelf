# Ordinary pathless dispatch on 8cc

`PoolAppend.Prepared.dispatch o q force` derives the following equality directly from the existing original `Source` and `Prepared` fields. It needs no proposed bytes or final read.

```lean
setClassPath staged text force none page false =
  insertDynamicString staged text (if force then 15 else 29) false none page false
```

The underlying `set_pathless` needs just the original view, ELF32 width, its actual ordered DYNAMIC string read, and absence of path tags in that read. It applies to either mode, any page and any counted operand. `Prepared` happens to require a nonempty operand; its other placement restrictions are unnecessary for the dispatch equation. Both sides return the same result including errors. This leaves insertion feasibility to the independent inner theorem.

The same original ELF32 identification gives `PoolAppend.names_of_class seen class_` for the original publisher input. Successful original view plus class byte 1 imply `pathNameSource input = .ok none`. The ABI stage's own original DYNAMIC read supplies the pathless dispatch observation. The two readings need not use the same file.

**Reuse.** The existing narrow-reader proof traces the actual StoredRunpath.header through the format selected by its table reader. DispatchNarrow takes that proof from the MIPS stored-reader packet, switches its two imports to the identical bind/prefix laws already present in the i386 graph, and exports its original-format lemma. NarrowNames uses the verbatim prior publication leaf. The storedMiss proof is the earlier ordinary-mode/ModeRoute helper. It propagates the same reader error through prepare and capacityPlan/Source, and derives the samePath false result through observe. No MIPS machine or same-spelling assumption enters the i386 dispatch theorem.

The genuine upstream no-rpath-i386 executable was acquired from immutable Git and staged separately for SYSV and Linux. For each ABI and both force settings, the actual dispatcher and insertion return byte-identical 11,424-byte files at 4096 and both return `rounded LOAD collision` at 8192. The original 64-bit path-name observer returns none. Lean 4.29.1 checked the dispatch and original-name results with only propext, Classical.choice and Quot.sound.

The proof endpoint uses 134 project modules, 33,446 physical lines and 317 distinct direct imports. The actual comparison driver costs one further module, 31 lines and one edge. The three compiled proof leaves span 134 lines including the two reused lower files; no production source or native binary changed. The replay consumes the source-bound 8cc product tier, the i386 Preparation/Prefix tier and the QueryTrace leaf in the publication tier. See `replay.py --help` for arguments.
