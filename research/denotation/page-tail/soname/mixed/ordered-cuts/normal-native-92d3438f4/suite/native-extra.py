"""Reopen emitted native files from the ordered-cuts fixture driver, including true @file arguments."""
import json, runpy,sys
from pathlib import Path
H=Path(__file__).resolve().parents[5]
def run(editor,report):
 f=H/'soname/mixed/ordered-cuts/extra.py';code=f.read_text();call="[lean,'--run',HERE.parent/'Run.lean',*flags]";assert code.count(call)==1;code=code.replace(call,"[lean,*flags]")
 # Observe counted slot bytes and the chosen ordered row directly on the published image.
 needle="            result.append(info)";code=code.replace(needle,"""            if not res.returncode:
                if src in ['in-place','trailing','interior','twice-tail','twice-early']:
                    headers,words=table(data)
                    info['chosenPathRows']=[i for i,v in enumerate(words) if int.from_bytes(v[:8],'little') in (15,29)]
                if label=='counted':
                    info['countedOccurrences']=[i for i in range(len(data)) if data.startswith(b'new\\0hidden\\0',i)]
                    info['printedPath']=subprocess.check_output([lean,'--print-rpath',out],text=True).strip()
            result.append(info)""")
 ns={'__name__':'native_extra','__file__':str(f),'table':runpy.run_path(str(f.parent/'exhaustive-observer.py'))['table']};exec(compile(code,str(f),'exec'),ns)
 data=ns['run'](editor.resolve(),None,[])
 report.write_text(json.dumps(data,indent=2)+'\n')

if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]))
