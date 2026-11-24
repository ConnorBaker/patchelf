# A versioned GNU package that needs two string indices

The target name occurs twice in the original dynamic string pool. An exported object reads the second byte of the DT_NEEDED index and another reads the low byte of the version-provider index. The two encodings satisfy different readers. GNU ld constructs the sections and aliases. The test reuses the maintained versioned providers, GNU library builder, dependency reader and dlopen driver.

| Actual in-place action | NEEDED index | Version provider index | Loaded provider result | Loaded index bytes |
| --- | ---: | ---: | ---: | --- |
| Original | 445 | 445 | 17 | 1, 189 |
| Replacement | 422 | 189 | 29 | 1, 189 |
| Print original and replace | 422 | 189 | 29 | 1, 189 |

The bare action had empty stdout. The print action wrote `libfirst.so\n`. Both published identical bytes, and GNU readelf found the new dependency and the CHECK_1 version requirement on the new provider. The regression checks these observations and the source discriminator. Other successful index assignments remain admissible.

The targeted file passed on ae6211e82, native SHA-256 `7913bdc46824e32b41fb4b2d06155e751d4d3b0c41ba1b9c0347f9f46525520b`. On 5738d9a6c, native `56b4093d5941148241577a3866d540587e1a3b84fde3d9b2843ab823050a3407`, the bare action exited 1 with `name assignment changes observed storage`.

Apply [test.patch](test.patch) to ae6211e82 in a private checkout. It adds 46 net physical lines to the maintained Python tests, including the single call-site replacement. The existing broader 172-line generator and driver stays in research. [Research matrix](../packages.py)

Run the one maintained test file from `editor/tests` with `EDITOR_BINARY` pointing to the native editor. The harness builds its pinned upstream comparison from Git.

```sh
python3 -B - <<'PY'
import os, tempfile
from pathlib import Path
import comparison as c
with tempfile.TemporaryDirectory() as tmp:
    w = Path(tmp)
    c.libraries(w)
    c.relocated_package.check(c.upstream(w), Path(os.environ['EDITOR_BINARY']).resolve(),
                              w, c.library, c.run, c.readelf, c.dynamic, c.OLD, c.NEW)
PY
```

The integrated test at `acd2ee2a4` adds 47 net lines. The main test passes its numeric DYNAMIC reader by keyword. The earlier four-group runner can still call the original signature. Both invocation forms were replayed on the selected binary, and the normal entry ran the new case.
