"""Exercise the two existing row cuts with two independently compiled-in scalar reads."""
import argparse
import os
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[4]
C = """#include <elf.h>
#include <stdlib.h>
extern Elf64_Dyn _DYNAMIC[];
int main(int argc, char **argv) {
  const Elf64_Dyn *row = &_DYNAMIC[strtoul(argv[1], 0, 10)];
  if (argc == 3) return (unsigned char)row->d_un.d_val;
  return row->d_tag == DT_DEBUG && row->d_un.d_ptr != 0 ? 42 : 73;
}
"""
LEAN = """import Editor.Dynamic
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    for terminal in [false,true] do
      if let .ok out := Editor.Dynamic.prependNames src 29 ["6".toUTF8] none terminal then
        IO.FS.writeBinFile (file ++ (if terminal then ".terminal" else ".head")) out
"""


def exercise(work, args):
    def exec_(*cmd, rc=0, env=None):
        p = subprocess.run(cmd, capture_output=True, cwd=work, env=env, timeout=45)
        assert p.returncode == rc, (cmd, p.returncode, p.stderr)
        return p.stdout

    (work/"order.c").write_text(C)
    src = work/"source"
    exec_("cc","-O2","-no-pie","-Wl,-z,max-page-size=4096,-z,common-page-size=4096","-o",src,"order.c")
    data = bytearray(src.read_bytes())
    def unpack(fmt, pos):
        return struct.unpack_from("<"+fmt, data, pos)
    assert unpack("H",18) == (183,)
    ph, sh = unpack("QQ",32)
    pw, pn, sw, sn = unpack("HHHH",54)
    segment, = (r for i in range(pn) if (r := unpack("II6Q",ph+pw*i))[0] == 2)
    sym, = (r for i in range(sn) if (r := unpack("II4QIIQQ",sh+sw*i))[1] == 2)
    pos, va = segment[2:4]
    rows = [unpack("QQ",at) for at in range(pos,pos+segment[5],16)]
    debug = next(i for i,row in enumerate(rows) if row[0] == 21)
    stop = next(i for i,row in enumerate(rows) if row[0] == 0)
    assert rows[stop-2][0] == 0x6fffffff and rows[stop-1][0] == 0x6ffffff0
    # Make the last active row's raw operand equal the stopped row's old operand.
    at = pos+16*stop
    data[at-32:at] = data[at-16:at] + data[at-32:at-16]
    struct.pack_into("<Q",data,at+8,1)
    files = [i for i in range(sym[4],sym[4]+sym[5],24) if data[i+4] == 4]
    assert len(files) >= 2
    cases = [("none",[],True,True),("debug",[(debug,8)],False,True),
             ("later",[(stop,1)],True,False),("both",[(debug,8),(stop,1)],False,False)]
    for name,subscribers,_,_ in cases:
        source = bytearray(data)
        for place,(idx,width) in zip(files,subscribers):
            struct.pack_into("<BBHQQ",source,place+4,1,0,0xfff1,va+16*idx+8,width)
        f = work/name
        f.write_bytes(source)
        f.chmod(0o755)
        exec_(f,str(debug),rc=42)
        exec_(f,str(stop),"byte",rc=1)
    cuts = work/"Cuts.lean"
    cuts.write_text(LEAN)
    exec_(args.lean,"--run",cuts,*(work/case[0] for case in cases),
          env={**os.environ,"LEAN_PATH":str(ROOT/"editor/.lake/build/lib/lean")})
    interp = work/"private-interpreter"
    interp.symlink_to("/lib/ld-linux-aarch64.so.1")
    for name,_,head,terminal in cases:
        f = work/name
        assert (work/(name+".head")).exists() == head
        assert (work/(name+".terminal")).exists() == terminal
        for cut,offered in [("head",head),("terminal",terminal)]:
            if offered:
                proposal = work/(name+"."+cut)
                proposal.chmod(0o755)
                exec_(proposal,str(debug),rc=73 if cut == "head" else 42)
                exec_(proposal,str(stop),"byte",rc=1 if cut == "head" else 41)
        for tool in [args.historical,args.current]:
            for mixed in [False,True]:
                out = work/(name+"-output")
                out.unlink(missing_ok=True)
                flags = [tool,*(["--set-interpreter",interp] if mixed else []),"--set-rpath","6","--output",out,f]
                if not (head or terminal):
                    exec_(*flags,rc=1)
                    assert not out.exists()
                    continue
                exec_(*flags)
                if mixed:
                    assert exec_(tool,"--print-interpreter",out) == os.fsencode(interp)+b"\n"
                else:
                    assert out.read_bytes() == (work/(name+(".head" if head else ".terminal"))).read_bytes()
                assert exec_(tool,"--print-rpath",out) == b"6\n"
                exec_(out,str(debug),rc=73 if head else 42)
                exec_(out,str(stop),"byte",rc=1 if head else 41)
        ref = work/("ref-"+name)
        exec_(args.upstream,"--set-rpath","6","--output",ref,f)
        assert exec_(args.upstream,"--print-rpath",ref) == b"6\n"
        exec_(ref,str(debug),rc=73)
        exec_(ref,str(stop),"byte",rc=90)
        print(name, "head",head, "terminal",terminal)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for n in ["historical","upstream","lean"]:
        p.add_argument("--"+n,required=True,type=Path)
    p.add_argument("--current",type=Path,default=ROOT/"editor/.lake/build/bin/patchelf")
    with TemporaryDirectory(prefix="patchelf-broader-cuts-") as directory:
        exercise(Path(directory),p.parse_args())
