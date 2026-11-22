"""Re-elect the real winner on both Conda zstd ZIP files and the alternative winner control."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import runpy

HERE=Path(__file__).resolve().parent
def sha(data):return hashlib.sha256(data).hexdigest()
def check(installed,root,run,lean,record=None,existing=None):
    path=existing or root
    runpy.run_path(str(HERE.parent/'fixtures.py'))['generate'](path,installed)
    consumer=runpy.run_path(str(HERE.parents[1]/'original-holes-validity/consumer/replay.py'))
    blob=consumer['record']()
    end=consumer['HOLE'][1]; start=end-len(blob); mid=consumer['MID']
    double=bytearray((path/'43-end').read_bytes());double[mid]=171;(path/'43-double').write_bytes(double)
    b=bytearray((path/'43').read_bytes());b[start:end]=blob;(path/'43-zip').write_bytes(b);b[mid]=171;(path/'43-zip-mid').write_bytes(b)
    observed={}
    def trial(n):
        f=path/n;out=path/('multiple-issued-'+n)
        if existing:
            assert (path/('m-status-'+n)).read_text().strip()=='0'
            text=(path/('m-result-'+n+'.log')).read_text().strip()
        else:text=run(lean,'--run','CoverCase.lean',f,out,'accepted')
        data=out.read_bytes();source=f.read_bytes()
        info=dict(source=sha(source),issued=sha(data),bytes=len(data),report=text)
        if 'zip' in n:
            archive=consumer['read_zip'](out)
            info.update(wholeArchive=archive,atOriginalOffset=data[start:end]==blob,
                        atOriginalRelativeOffset=data[len(data)+start-len(source):len(data)+end-len(source)]==blob,
                        rawRecordCopies=data.count(blob),stateAtMarker=data[mid],last=data[-1])
        return n,info
    with ThreadPoolExecutor(max_workers=3) as ex:observed=dict(ex.map(trial,['43-zip','43-zip-mid','43-double','40-mid']))
    results=dict(artifact=sha(installed.read_bytes()),request=b'$ORIGIN/../lib'.hex(),observations=observed)
    for n,h in [('43-zip','60e8cc3c81e48941ed6f516aaec974ae8ae05fe19a6dae75c639dddf6768eaed'),
                ('43-zip-mid','28735638d9bfa013eb3a9a4f9bbf784d2262c815b1ade890143add9b5586bbe4')]:
        assert observed[n]['issued']==h
    header=(HERE.parents[1]/'restored-header/HeaderSupport.lean').read_text().split('def main',1)[0]
    probe=root/'HeaderControl.lean'
    probe.write_text('import OriginalCover\n'+header+'''def main : IO Unit := do
  for n in ([62,63,64] : List UInt8) do
    let src := image n true
    let raw := image n false
    let pe ← IO.ofExcept ((parse src).mapError reprStr)
    let out ← IO.ofExcept (FileTrailer.restore src pe.elf (FileTrailer.split src pe.elf) raw)
    let admitted := (Winner.coverage src pe).isOk
    unless admitted == (n != 62) && (validateBytes out).isOk == admitted do
      throw (IO.userError "wrong literal-header boundary")
    IO.println s!"{n} coverage={admitted} restored={repr (validateBytes out)}"
''')
    results['header']=run(lean,'-DwarningAsError=true','--run',probe)
    if record:(record/'controls.json').write_text(json.dumps(results,indent=2)+'\n')
    else:assert results==json.loads((HERE/'controls.json').read_text())
