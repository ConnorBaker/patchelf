"""Usage: python3 historical.py PATH/TO/release-coverage-gap OUT.json"""
from collections import Counter
import hashlib
import os
import subprocess
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import sys
import tarfile

root=Path(sys.argv[1])
def sha(b): return hashlib.sha256(b).hexdigest()
def read(name): return json.loads((root/name).read_text())
def clean(s): return ''.join(s.split())
class Main(HTMLParser):
    def __init__(self):
        super().__init__()
        self.open=[]
        self.text=[]
        self.links=[]
    def handle_starttag(self,t,attrs):
        if t=="a" and "main" in self.open: self.links.append(dict(attrs).get("href") or "")
        if t not in 'area base br col embed hr img input link meta param source track wbr'.split():
            self.open.append(t)
    def handle_endtag(self,t):
        if t in self.open: del self.open[len(self.open)-self.open[::-1].index(t)-1:]
    def handle_data(self,text):
        if 'main' in self.open and not set(self.open).intersection({'script','style','h1','nav'}):
            self.text.append(text)
records=read('coverage.json')['rows']
bodies={r['tag_name']:(r['body'] or '').encode() for r in read('freshness-20261116/releases.json')}
for r in records:
    assert r['body_sha256']==sha(bodies[r['tag']]) and r['github_body_read']
manuals={}
with tarfile.open(root/'canonical44-html.tar.gz') as html, tarfile.open(root/'canonical44-notes.tar.gz') as notes:
    for r in read('canonical-html-comparison.json'):
        tag=r['version']; b=notes.extractfile(tag+'.body').read(); h=html.extractfile(tag+'.html').read()
        assert sha(b)==r['body_sha256'] and sha(h)==r['html_sha256']
        parser=Main(); parser.feed(h.decode()); parser.close()
        assert clean(''.join(parser.text))==re.sub(r'←[^←]*?→$','',clean(b.decode()))
        manuals[tag]={'html_sha256':sha(h),'body_sha256':sha(b)}
        def pr_ids(text): return {int(n) for n in re.findall(r'leanprover/lean4/pull/(\d+)\b',text)}
        old=pr_ids(' '.join(parser.links))
        manual_source=subprocess.check_output(['git','-C',os.environ['LEAN_REFERENCE_MANUAL'],'show',
            '380a5845c265abde0d4de38bba2f99f8a50519e7:Manual/Releases/'+tag.replace('.','_')+'.lean'], text=True)
        current=pr_ids(manual_source)
        manuals[tag].update(historical_pr_links=len(old),current_pr_links=len(current),
            newly_linked_pr_ids=sorted(current-old),no_longer_linked_pr_ids=sorted(old-current))
files=['coverage.json','freshness-20261116/releases.json','canonical44-html.tar.gz','canonical44-notes.tar.gz','canonical-html-comparison.json','early-rc-review.json','middle-rc-review.json','recent-rc-review.json','stable-extra-review.json']
out={'inputs':{s:sha((root/s).read_bytes()) for s in files},'github_verified_bodies':len(records),
    'historical_review_record_labels':dict(Counter(r['github_body_review'] for r in records)),
    'verified_main_texts':manuals}
Path(sys.argv[2]).write_text(json.dumps(out,indent=2)+'\n')
