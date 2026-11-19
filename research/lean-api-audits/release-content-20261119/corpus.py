"""Reconcile ordinary GitHub release bodies with pinned official manual sources.

Usage: python3 corpus.py /path/to/release-tag-pins.json /tmp/corpus.json
Optionally append the historical release-coverage-gap/coverage.json to validate its
body pins and reviewer metadata. Set LEAN_REFERENCE_MANUAL to a local clone of leanprover/reference-manual.
"""
import os
import subprocess
import hashlib
import json
from pathlib import Path
import re
import sys
from urllib.request import Request, urlopen

manual_commit = '380a5845c265abde0d4de38bba2f99f8a50519e7'
api = 'https://api.github.com/repos/leanprover/'
pins = json.loads(Path(sys.argv[1]).read_text())['rows']
sha = lambda b: hashlib.sha256(b).hexdigest()
def fetch(url):
    with urlopen(Request(url, headers={'User-Agent':'patchelf-lean-release-audit'}), timeout=60) as response:
        return response.read()
def prs(text):
    return set(map(int, re.findall(r'leanprover/lean4/pull/(\d+)\b', text)))
repo=Path(os.environ['LEAN_REFERENCE_MANUAL'])
paths=subprocess.check_output(['git','-C',str(repo),'ls-tree','-r','--name-only',manual_commit,'Manual/Releases'],text=True).splitlines()
paths=[p for p in paths if re.fullmatch(r'Manual/Releases/v4_\d+_\d+\.lean',p)]
def manual(path):
    blob=subprocess.check_output(['git','-C',str(repo),'show',manual_commit+':'+path])
    text = blob.decode()
    tag = Path(path).stem.replace('_','.')
    return tag, {'path':path, 'sha256':sha(blob), 'bytes':len(blob),
                 'sections':re.findall(r'^# (.+)$',text,re.M),
                 'pr_references':len(prs(text))}, prs(text)
manuals = {k:(row,ids) for k,row,ids in map(manual,paths)}
releases={}
for i in range(1,20):
    page=json.loads(fetch(api+f'lean4/releases?per_page=100&page={i}'))
    releases.update((x['tag_name'],x) for x in page)
    if len(page)<100: break
history = {}
if len(sys.argv)>3:
    history = {r['tag']:r for r in json.loads(Path(sys.argv[3]).read_text())['rows']}
rows = []
for pin in pins:
    tag=pin['tag']
    body=(releases[tag]['body'] or '').encode()
    reviewed_hash=pin['live_recheck_body_sha256']
    if sha(body)!=reviewed_hash:
        raise RuntimeError(f'{tag} changed after snapshot; review new body before accepting it')
    version=tag.split('-')[0]
    family=version if version in manuals else '.'.join(version.split('.')[:2])+'.0'
    ids=prs(body.decode())
    matching = manuals[family][1]
    row={'tag':tag,'sha256':sha(body),'bytes':len(body),'manual':family,
         'body_pr_count':len(ids),'body_refs_outside_manual':sorted(ids-matching)}
    if h:=history.get(tag):
        row.update(historical_body_changed=h['body_sha256']!=sha(body),
                   historical_body_review=h['github_body_read'],
                   included_in_44_manual_ledger=h['canonical_family_in_44ledger'])
    rows.append(row)
result={'manual_commit':manual_commit,'manuals':{k:v[0] for k,v in sorted(manuals.items())},
        'release_bodies':rows,'method':'PR identifiers are references in published text. They do not measure feature coverage or inspection of linked PR implementation.'}
Path(sys.argv[2]).write_text(json.dumps(result,indent=2)+'\n')
