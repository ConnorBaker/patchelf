# Which address does the running program read?

Each fresh process looked up four 16-bit objects, called the versioned function, and read the active glibc link map for that same handle. The objects kept their virtual offsets 130712, 130728, 1268 and 130744 and their values 377, 387, 377 and 403 across all five files. Both replacement files resolved `libanswer.so` through the dependency and version requirement. [Runtime reader](link-map.py) · [Five process records](link-map.jsonl)

| Input | File bytes | Pool bytes | Active DYNAMIC offset from load base | Active SONAME index | Original SONAME object | Provider result |
|---|---:|---:|---:|---:|---:|---:|
| Original | 68,360 | 435 | 130704 | 387 | 387 | 17 |
| DYNAMIC moved | 68,360 | 435 | 130368 | 387 | 387 | 17 |
| Replacement after moving DYNAMIC | 68,360 | 445 | 130368 | 435 | 387 | 53 |
| Replacement keeping the objects at the active rows | 262,982 | 65,926 | 130704 | 387 | 387 | 53 |
| SONAME edit keeping the objects at the active rows | 68,360 | 441 | 130704 | 387 | 387 | 17 |

The 65,926-byte bound assumes the low 16 bits of two active index words remain 377 and 387. The program reads 387 from its original object when the active SONAME index becomes 435. The shipped check selects symbols overlapping the active DYNAMIC table on each file. Moving it changes that roster from six entries to zero, and the original-to-final check refuses. The smaller file is a feasible realization for the observed program. Its two research construction steps have a weaker guarantee than the shipped file theorem. [Bound using the actual string reader](Bound.lean) · [Roster check](Detached.lean) · [Editor implementation](../../../../../editor/Editor/Dynamic.lean)
