"""Quote the independently linked original and small symbol-ownership variants by value."""
import re
from itertools import groupby
from pathlib import Path
def literal(data):return '⟨#['+','.join(map(str,data))+']⟩'
def quote(w):
    b=(w/'installed/independent.so').read_bytes();chunks=[]
    for t in re.split(b'(\0{16,})',b):
        if t and not any(t):chunks.append(f'⟨Array.replicate {len(t)} 0⟩')
        else:chunks.extend(literal(t[i:i+64]) for i in range(0,len(t),64))
    def balanced(xs):
        if len(xs)==1:return xs[0]
        i=len(xs)//2
        return '('+balanced(xs[:i])+' ++ '+balanced(xs[i:])+')'
    lines=['import Editor.Dynamic','namespace PackageInput']
    lines.extend(f'private def p{i} : ByteArray := {c}' for i,c in enumerate(chunks))
    lines.append('def independent : ByteArray := '+balanced([f'p{i}' for i in range(len(chunks))]))
    for name in ('high','low'):
        alt=(w/f'installed/{name}.so').read_bytes();assert len(alt)==len(b)
        changes=[]
        for differ, span in groupby(range(len(b)),lambda i:alt[i]!=b[i]):
            if differ:
                span=list(span)
                changes.append(f'({span[0]},{literal(alt[span[0]:span[-1]+1])})')
        lines.append(f'def {name} := Editor.Header.emit independent ['+','.join(changes)+']')
    (w/'Fixture.lean').write_text('\n'.join(lines+['end PackageInput','']))
if __name__=='__main__':quote(Path.cwd())
