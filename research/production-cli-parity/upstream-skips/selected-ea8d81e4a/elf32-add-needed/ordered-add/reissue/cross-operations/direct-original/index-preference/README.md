# Equal spelling, distinct value words

Bounded audit of `ceeccc32e`'s actual `neededSlots`, not a global policy replacement. Its `old.find?` always selects the first witnessed index for a wanted spelling, even when the row's current value already spells that name. This is unobserved representation on a plain sibling, but an **avoidable acceptance restriction** when an actual enrolled object observes that value word. It is not a silently accepted corruption: the final object check detects it.

## Source and actual caller

`Generate.lean` uses the shipped ELF readers/schemas/writer on the existing 8,184-byte `equal` input (canonical generator `53bb0b97b28a`, `ordered-cursor/staged/replay.py --filtered`). It puts `libfoo.so\0` at the original undefined weak `__gmon_start__` spelling, changes the first NEEDED to that index, and uses the original DT_DEBUG row as another NEEDED for `libbar.so`. The two `libfoo.so` indices are **34 and 116**. This is a constructed original-source delimiter, not an unchanged package or a new guest-execution result.

The plain variant's ordered linked/runtime NEEDEDs are `[foo,foo,bar,libc]`; the independent fixed reader has `[bar,foo,libc]`. The held variant additionally declares local `STT_OBJECT` symbol 1 in the allocated DYNAMIC section, size 4, at the later NEEDED value word: physical cell **8020**, initial value **116**. The source's actual `i386PathObjects` succeeds and observes that word through both its declared file payload and page mapping. No raw-byte watch replaces the actual object observer.

Actual ordinary command:

```
--replace-needed libbar.so libfoo.so --output OUTPUT INPUT
```

| Actual implementation | Plain sibling | Retained-object source | Interpretation |
|---|---|---|---|
| selected c5 native SHA `067601fe6bf08e48011667eed3a5ceebbdb197ee18c867fd518e5008cb175f9d` | success | success | named/runtime requested names and object retained; independent fixed reader remains stale `bar` |
| authentic b14 VM (same reached c5 rename branch) | same bytes as c5 | same bytes as c5 | confirms selected native comparison |
| cee normal Main | success | **refuses**, sentinel/mode 0640 retained | first candidate changes object; legacy fallback then fails fixed-role check |
| preference alternative `e8c3245a26eb127cafb19c6df812851ec1546f36` | success | **success**, 8,184 bytes | all four dependency readings and the actual combined retained guards pass |

The actual cee candidate changes linked indices `[34,116,126,74]` to `[34,34,34,74]`; `i386PathObjects` differs and `checkDependencyRequest` reports `direct dependency changes an object`. The normal caller catches that attempt, tries the legacy route, and finally refuses with `ordered dependency roles differ`. The alternative retains `[34,116,34,74]`, and the actual final combined guard returns `.ok ()` (objects, imports, relocations, nine names, requested roles and applicable version checks). Source files are unchanged by every invocation; output mode/sentinel metadata is recorded.

Thus cee loses an old **normal success**, but that old result does not meet the stronger four-reader request. This control does not show loss of an old success already useful under that complete contract. It instead proves that cee's refusal is not forced by the requested and retained readings: the alternative realizes them on the same source. The plain sibling shows why index canonicalization alone is not a semantic correctness failure.

## Alternative is not dominance

The two-line choice (net **+1** product line) keeps a chosen row's original index when `old.lookup row.value` already spells the wanted name; otherwise it uses the existing first witness. Only Flags/Main were recompiled; no new parser, schedule or native binary was built. The actual whole Main remains 146 modules/343 imports, growing **34,108 -> 34,109 physical lines**. `alt.gz` authenticates every source/facet/direct import; the other 144 module records equal `new.gz` exactly.

This is **an alternative policy, not a proved reverse-inclusion or dominance law**. At a shared physical value word, reader A can already observe its wanted name at index k while reader B needs a different name; a common first index j can satisfy both. Independent unchanged-index preferences may ask for k and j and conflict even though both-first succeeded. Actual `MappedRequirements.elect` independently reads linked/runtime names and does not impose their equality. A source-site intersection of admissible offsets, or a checked preferred-then-first choice, needs a separate argument. Root assigned that integration independently; this experiment neither changes selection nor imports a proof-only cone into production.

## Reproduction and scope

`inputs-outputs.tar.gz` preserves all three source inputs and eight normal-command outputs/sentinel results by value. `Generate.lean`, `Observe.lean`, `results.json`, `alternate-results.json` and `selected.json` distinguish actual normal commands from direct candidate observations. The selected native was decompressed by value from its immutable verified cache and SHA-checked; no native compiler or guest was run. There is no new claim about whole loader validity or arbitrary opaque consumers.

Use a complete authenticated cee 146-module VM prefix and existing selected native:

```
python3 replay.py --lower /path/to/cee-vm --sdk /path/to/lean-4.29.1/bin \
  --selected-native /path/to/selected-c5 --report replay.json
```

The replay verifies every frozen cee source/facet, builds only the two causal alternative modules in a self-cleaning tier, compares six selected/cee/alternative normal commands, and runs the actual combined guard on the retained-object output. The extra two b14 VM runs are recorded separately and byte-match the selected native. No dominance theorem or generic source-useful theorem is asserted by this finite comparator.

## Retirement

All named borrowers released. The scoped registered-root/intermediate-symlink and same-user process checks were empty immediately before and after removal of the owned tier and pointer. `cleanup.json` records the bounded roots and exclusions. Removal recovered **174,927,872 last-link allocated bytes**; the permanent native archive and Git evidence remain. No donor or user data was removed.
