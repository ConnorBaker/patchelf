"""Run four source-pinned maintained package comparisons on a private release stage."""
import sys
from pathlib import Path

tests, candidate, reference, scanner, work = (Path(x).resolve() for x in sys.argv[1:])
sys.path.insert(0, str(tests))
import comparison as c

work.mkdir()
c.libraries(work)
c.relocated_package.check(reference, candidate, work, c.library, c.run, c.readelf, c.OLD, c.NEW)
c.named_paths.check(reference, candidate, work, c.run, c.library, c.sections, c.dynamic)
c.resolution_note.check(reference, candidate, work, c.run, c.sections)
c.store_hashes(reference, candidate, work, scanner)
