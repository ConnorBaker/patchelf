import hashlib, json, subprocess, sys
from pathlib import Path
editor, table, stage = map(Path,sys.argv[1:])
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
records=[]
stage.mkdir(exist_ok=False)
for row in json.loads((table/'results').read_text()):
    name=f"{row['position']}-{row['hole']}-{row['trailer']}"
    src=table/'files'/name
    out=stage/name
    assert digest(src)==row['original'] and not out.exists()
    done=subprocess.run([editor,'--remove-rpath','--output',out,src],capture_output=True)
    assert done.returncode==0 and digest(src)==row['original'],(name,done.stderr)
    printed=subprocess.run([editor,'--print-rpath',out],capture_output=True)
    assert printed.returncode==0 and printed.stdout in (b'',b'\n'),(name,printed.stdout)
    result=digest(out)
    assert result==row['removed'],(name,result)
    records.append(dict(case=name,source=row['original'],output=result,prior_a2ff=row['removed'],
                        removal_status=done.returncode,removal_stdout=done.stdout.hex(),removal_stderr=done.stderr.hex(),
                        print_status=printed.returncode,print_stdout=printed.stdout.hex(),print_stderr=printed.stderr.hex()))
(stage/'native.json').write_text(json.dumps(dict(executable=digest(editor),controls=records),indent=2)+'\n')
