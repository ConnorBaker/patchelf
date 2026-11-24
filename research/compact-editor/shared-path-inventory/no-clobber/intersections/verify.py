"""Check the actual interval callers against their original definitions."""
from pathlib import Path
import re, subprocess, sys, tempfile

repo=Path(__file__).resolve().parents[5]
editor=Path(sys.argv[1]).resolve()
with tempfile.TemporaryDirectory() as temp:
    for module,functions in [('Header',['filePagesWith','fileReaders','preserves']),
                             ('Dynamic',['retire','objectWindows','tailPool?'])]:
        source=Path('Editor')/(module+'.lean')
        old=subprocess.check_output(['git','-C',repo,'show',f'18b26c364:editor/{source}'],text=True)
        current=(editor/source).read_text()
        for name in functions:
            start=r'(?m)^(?:(?:private|protected) )?def '+re.escape(name)+r'(?=[ (])'
            original=old[re.search(start,old).start():]
            original=original[:re.search(r'\n(?=\S)',original).start()].rstrip()
            idx=re.search(start,current).start()
            idx+=re.search(r'\n(?=\S)',current[idx:]).start()
            auxiliary='original_'+name.rstrip('?')
            definition=original.replace('def '+name,'def '+auxiliary,1)
            current=current[:idx]+f'\n\n{definition}\n\nexample : @{name} = @{auxiliary} := rfl\n'+current[idx:]
        proof=Path(temp)/(module+'.lean')
        proof.write_text(current)
        subprocess.run(['lake','env','lean',proof],cwd=editor,check=True)
    subprocess.run(['lake','env','lean',Path(__file__).with_name('Intervals.lean').resolve()],cwd=editor,check=True)
