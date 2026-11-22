"""Observe candidate, preparation, publication and one-byte controls on the final Lean prefix."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import tempfile
from replay import HERE, NAME, REQUEST, build_input, named, run, table


def main():
    args = argparse.ArgumentParser(description=__doc__)
    for flag in ['repo', 'editor', 'report']:
        args.add_argument('--'+flag, required=True, type=Path)
    opts = args.parse_args()

    def measure(name, *params):
        code, out, err = run([opts.editor, '-DwarningAsError=true','--run',HERE/(name+'.lean'),*params])
        assert code==0, (code,out,err)
        return out.splitlines()

    with tempfile.TemporaryDirectory(prefix='patchelf-named-stage-') as tmp:
        work = Path(tmp)
        src, published, erased = (work/k for k in ('src','file','erased'))
        src.write_bytes(named(build_input(opts.repo,work,'compact'),False,True,NAME))
        src.chmod(0o755)
        measure('MainOnly','--force-rpath','--set-rpath',REQUEST,'--output',published,src)
        stages = measure('FinalStages',src,REQUEST,work/'raw')
        hashes = {f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in [*work.glob('raw.*'),published]}
        assert hashes['raw.typed'] == hashes['raw.typed.ready'] == hashes['file']
        measure('Erase',src,erased)
        data = bytearray(published.read_bytes())
        rows, _, _ = table(data)
        syms, = [r for r in rows if r[1]==11]
        pool = rows[syms[6]]
        names = data[pool[4]:pool[4]+pool[5]]
        offsets = []
        for at in range(syms[4], syms[4]+syms[5], syms[9]):
            name, _, _, idx, va, size = struct.unpack_from('<IBBHQQ',data,at)
            if names[name:].split(b'\0')[0] == b'octet':
                assert size==1
                offsets.append(rows[idx][4]+va-rows[idx][3])
        offset, = offsets
        assert data[offset]==109
        data[offset] = 108
        damaged = work/'damaged'
        damaged.write_bytes(data)
        result = dict(stages=stages, hashes=hashes, damageOffset=offset,
                      genuine=measure('Retain',src,published), damage=measure('Retain',src,damaged),
                      erased=measure('Retain',erased,published))

        # A one-letter change to the target shstrtab creates a cache absent on the original.
        wc = work/'control';wc.mkdir()
        raw = build_input(opts.repo,wc,'late')
        lookalike = b'.note.nixos.ldCache'
        src.write_bytes(named(raw,False,False,lookalike))
        measure('MainOnly','--force-rpath','--set-rpath',REQUEST,'--output',published,src)
        data = bytearray(published.read_bytes())
        rows,names,names_id = table(data)
        index = rows[names_id][4] + names.index(lookalike) + lookalike.index(b'C')
        assert data[index] == ord('C')
        data[index] = ord('c')
        damaged.write_bytes(data)
        result.update(targetControl=measure('Target',src,published,REQUEST),
                      targetFlip=measure('Target',src,damaged,REQUEST),targetFlipOffset=index)
    opts.report.write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':
    main()
