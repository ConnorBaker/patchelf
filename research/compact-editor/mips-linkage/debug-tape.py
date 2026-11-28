"""Reapply the ordinary rooted numeric postcondition to a pinned upstream DEBUG insertion."""
import argparse
import gzip
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
r = runpy.run_path(str(HERE / 'debug-rows.py'))


def check(upstream, work, published=False):
    packet = HERE.parents[1]/'production-cli-parity/foreign-official-mips-pages/version-filename-origin'
    data = bytearray(gzip.decompress((packet/'source.gz').read_bytes()))
    def write(name,raw):
        f = work/name
        f.write_bytes(raw)
        return f
    def read(a,b,answer):
        got = subprocess.check_output(['lake','env','lean','-DwarningAsError=true','--run',HERE/'DebugTape.lean',a,b],
                                      cwd=HERE.parents[2]/'editor',text=True).strip()
        print(b.name,got,flush=True)
        assert got == answer
    p,_,active,_ = r['dynamic'](data)
    i, = [j for j,(t,_) in enumerate(active) if t==21]
    data[p+8*i:p+8*len(active)] = data[p+8*(i+1):p+8*(len(active)+1)]
    src = write('source',data)
    p,_,active,rest = r['dynamic'](data)
    for correct in (False,True):
        raw = data.copy()
        for i,(t,v) in enumerate([(21,0)]+active+rest[:1]):
            n = (v-8) % 2**32 if correct and t==r['REL'] else v
            r['PAIR'].pack_into(raw,p+8*i,t,n)
        out = write('front-'+str(correct),raw)
        read(src,out,'raw=false, transported=Except.ok true' if correct else 'raw=true, transported=Except.ok false')
    out = work/'upstream'
    if published:
        out.write_bytes(upstream.read_bytes())
    else:
        subprocess.run([upstream,'--add-debug-tag','--output',out,src],check=True)
    read(src,out,'raw=false, transported=Except.ok true')
    broken = bytearray(out.read_bytes())
    s, = [q for q in r['directory'](broken,False) if r['word'](broken,q+4)==6]
    r['WORD'].pack_into(broken,s,0)
    read(src,write('unnamed',broken),'raw=false, transported=Except.error "cannot find section \'.dynamic\'"')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('upstream',type=Path)
    cli.add_argument('--published',action='store_true',help='input is the pinned upstream publication itself')
    args = cli.parse_args()
    with TemporaryDirectory(prefix='elf-debug-tape-') as tmp:
        check(args.upstream.resolve(),Path(tmp),args.published)
