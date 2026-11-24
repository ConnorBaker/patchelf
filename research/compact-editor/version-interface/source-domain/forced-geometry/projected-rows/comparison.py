"""Reconstruct the former source qualifier and lift its positive admission to the file entry."""
import subprocess as sp
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = Path(sp.check_output(["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
REV = "6e2c9c9f83f2262b1441191a0618f1922251935f"

def reconstruct(p):
    def prior(name):
        return sp.check_output(["git", "-C", REPO, "show", f"{REV}:editor/proofs/{name}.lean"], text=True)

    s=prior('ForcedGeometry')
    z=prior('NeededGeometry')
    st=z[z.index('theorem tableWrite'):z.index('private theorem oneDirectory')]
    away=s[s.index('private theorem away'):s.index('deriving instance')]
    prefix=s[:s.index('namespace ForcedGeometry')].replace('import NeededGeometry','import ForcedGeometry\nopen private write_middle middle from Editor.DynamicPrefixProof')
    body=s[s.index('def certify'):s.index('\nend ForcedGeometry')].replace('NeededGeometry.tableWrite','tableWrite').replace(':= changedLiveRowTable',':= Editor.Dynamic.changedLiveRowTable')
    code=prefix+'namespace PriorGeometry\nopen ForcedGeometry\n'+st+away.replace('private theorem away','theorem away')+body+'\nend PriorGeometry\n'
    (p/'SourceBefore.lean').write_text(code)
    boundary=body.index('  return ⟨orig,fresh')
    old=body[boundary:].strip()[7:]
    b=body[:boundary]
    b=b.replace('def certify ', 'def certified ').replace('Option (Changed src (writes src tagPos newTag poolPos raw))','Option {v : Changed src (writes src tagPos newTag poolPos raw) // ForcedGeometry.certify src tagPos newTag poolPos raw = some v}')
    inc=(HERE/'inclusion.lean.inc').read_text()
    (p/'SourceInclusion.lean').write_text(prefix.replace('import ForcedGeometry','import SourceBefore')+'open ForcedGeometry\nnamespace PriorGeometry\n'+(HERE/'helpers.lean.inc').read_text()+b+'  let result : Changed src puts := '+old+'\n'+inc)

    fit=prior('PathConstruction').split('def certify (src',1)[1].split('/-- A fitting',1)[0].replace('← ForcedGeometry.certify ', '← geom ')
    wheel=prior('Compound').split('def first (src',1)[1].split('end Wheel',1)[0].replace('← FitPath.certify ','← fit ')
    # Proof terms are irrelevant to the constructor. Use the exact selected file contract.
    file=(p/'WheelFile.lean').read_text().split('def construct (src',1)[1].split('end Wheel',1)[0].replace('← first src','← firstStage src')
    template = (HERE/'Clients.lean.in').read_text()
    for token, body in [('@FIT@',fit), ('@WHEEL@',wheel), ('@FILE@',file)]:
        assert template.count(token) == 1
        template = template.replace(token,body)
    (p/'SourceClients.lean').write_text(template)
