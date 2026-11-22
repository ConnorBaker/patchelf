from pathlib import Path
import difflib
import re

def generate(prefix, upper, reference, preserve_names=True):
    f = Path(prefix)/'Patchelf/CLI/Flags.lean'
    m = Path(prefix)/'Patchelf/Elf/MappedPathSet.lean'
    old = m.read_text()
    cert = (reference/'Certified.lean').read_text().split('namespace Certified\n',1)[1].split('end Certified',1)[0].strip()
    renames = {'accepted':'acceptElected','elected':'checkElected','inspect':'checkedCandidate',
               'finishKnown':'finishChecked','finishBytes':'finish','checked':'check','remaining':'chooseChanged','chooser':'chooseSet'}
    def rename(s):
        return re.sub(r'\b('+'|'.join(renames)+r')\b',lambda q: renames[q[0]],s)
    i = cert.index('def finishKnown ')
    m1 = old.index('def checkElected ')
    m2 = old.index('/-- The finite source demand set',m1)
    f1 = old.index('def finish (')
    f2 = old.index('/-- A bounded storage realization',f1)
    update = old[:m1]+rename(cert[:i])+old[m2:f1]+rename(cert[i:])+'\n\n'+old[f2:]
    # Only declaration names change. Defaulted public signatures remain usable by the normal source callers.
    src = f.read_text(); start = src.index('def storedMode? '); end = src.index('def ordinaryPathInput ', start)
    stored = (reference/'Stored.lean').read_text().split('namespace Certified\n',1)[1].split('end Certified',1)[0].strip()
    stored = (stored.replace('def storedMode ','def storedMode? ').replace('(pathNameSource','(ClassView.pathNameSource')
              .replace('(accepted ','(ClassView.MappedPathSet.acceptElected ').replace('(remaining ','(ClassView.MappedPathSet.chooseChanged '))
    # Preserve the original public named argument interface as well as positional behavior.
    for wrapper in (['checkElected', 'check', 'finish'] if preserve_names else []):
        begin = update.index('def '+wrapper+' (')
        stop = update.index('\n\n',begin)
        body = re.sub(r'\bs\b','source',update[begin:stop])
        if wrapper == 'checkElected': body = re.sub(r'\bt\b','target',body)
        update=update[:begin]+body+update[stop:]
    updates = [(m,update),(f,src[:start]+stored+'\n\n'+src[end:])]
    patch=[]
    for path,text in updates:
        rel=path.relative_to(prefix);dest=upper/rel;dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_text(text)
        patch.extend(difflib.unified_diff(path.read_text().splitlines(True),text.splitlines(True),'a/lean/'+str(rel),'b/lean/'+str(rel)))
    return ''.join(patch)
