"""Check which generic qualifier computations are shared by the frozen comparison."""
import argparse, hashlib, json
from pathlib import Path
ap=argparse.ArgumentParser(description=__doc__)
for name in ('old','new','output'):
    ap.add_argument('--'+name,required=True,type=Path)
a=ap.parse_args()
root=Path(__file__).resolve().parent
h=lambda b:hashlib.sha256(b).hexdigest()
old=(a.old/'SonameProjection.lean').read_bytes()
new=(a.new/'SonameProjection.lean').read_bytes()
body=old[old.index(b'def qualifyLinked'):old.index(b'#print axioms qualifyAction')]
base=(root/'BaselineAction.lean').read_bytes()
assert body in base
prefix=old[old.index(b'deriving instance DecidableEq'):old.index(b'theorem program_field')]
assert prefix in new
s=(a.old/'MappedElection.lean').read_bytes()
support=s[s.index(b'def nominalRows'):s.index(b'theorem selectors')]
assert support in (a.new/'MappedElection.lean').read_bytes()
ty=old[old.index(b'structure ActionReadback'):old.index(b'def qualifyAction')]
assert ty in new
a.output.write_text(json.dumps(dict(old_source=h(old),new_source=h(new),baseline=h(base),old_qualifiers_and_witness=h(body),common_cell_prediction_and_rows=h(prefix),common_election_support=h(support),same_action_readback=h(ty)),indent=2)+'\n')
