from pathlib import Path
import json,sys
base,path,out=map(Path,sys.argv[1:])
older,newer=({r['name']:r for r in json.loads(p.read_text())} for p in (base,path))
chunks=['import Lean','import Patchelf.Elf.ByteRoundtrip','open Lean Elab Command']
for n,r in older.items():
    if r['private'] or r['type']==newer[n]['type']: continue
    assert r['levels']==[]
    chunks += ['run_cmd do', '  let old : Expr := '+r['type'].replace('\n','\n    '),
               '  let n := `'+n,
               '  liftCoreM <| addDecl <| .thmDecl { name := n ++ `oldStatement, levelParams := [], type := old, value := mkConst n }']
out.write_text('\n'.join(chunks)+'\n')
