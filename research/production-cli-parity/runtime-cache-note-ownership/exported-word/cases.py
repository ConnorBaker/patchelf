import sys,struct,hashlib,subprocess,json,os
from pathlib import Path
D=Path.cwd()
base=D/'donor'
load=Path(os.environ['CACHE_LOADER'])
raw=(base/'runpath-cached-before-objcopy-output.so').read_bytes()
path_text=(D/'storepath').read_text().strip()
spelling=b'/tmp/patchelf-cache-tag-mode-os746rkh/default'
assert raw.count(spelling)==2 and len(os.fsencode(path_text))==len(spelling)
raw=raw.replace(spelling,os.fsencode(path_text))
def sections(b):
 shoff,=struct.unpack_from('<Q',b,40); width,count,shstr=struct.unpack_from('<HHH',b,58)
 rows=[struct.unpack_from('<IIQQQQIIQQ',b,shoff+i*width) for i in range(count)]
 r=rows[shstr]; names=b[r[4]:r[4]+r[5]]
 return [(names[r[0]:].split(b'\0',1)[0],shoff+i*width,r) for i,r in enumerate(rows)]
def cases():
 for kind in ['exact','search']:
  for claim in ['both','runtime','named','neither']:
   b=bytearray(raw)
   _,sh,r=next(x for x in sections(b) if x[0]==b'.note.nixos.ldcache')
   namesz,size,ty=struct.unpack_from('<III',b,r[4]); desc=r[4]+12+((namesz+3)//4)*4
   name=b'libdependency.so'; marker=b'=' if kind=='exact' else b'?'
   hint=os.fsencode(Path((D/'overridepath').read_text().strip())/('libdependency.so' if kind=='exact' else ''))
   data=name+b'\0'+marker+hint+b'\0\0'
   assert len(data)<=size
   b[desc:desc+size]=data.ljust(size,b'\0')
   if claim in ['runtime','neither']: struct.pack_into('<I',b,sh,r[0]+1)
   if claim in ['named','neither']: struct.pack_into('<I',b,r[4]+8,ty^1)
   path=D/(kind+'-'+claim+'.so')
   if not path.exists():path.write_bytes(b)
   yield path
def probe(f):
 a=subprocess.run([load,'--inhibit-cache',base/'driver',f],capture_output=True,text=True,env={'LD_LIBRARY_PATH':str(load.parent.parent),'LD_DEBUG':'libs','LC_ALL':'C'})
 b=f.read_bytes()
 return dict(sha=hashlib.sha256(b).hexdigest(),size=len(b),call=a.stdout.strip(),rc=a.returncode,hits=[l.strip() for l in a.stderr.splitlines() if ('trying cached file=' in l or 'RESCACHE' in l) and ('note-role' in l or 'RESCACHE' in l)],mode=subprocess.run(['readelf','-dW',f],capture_output=True,text=True).stdout.split('PATH)')[0].splitlines()[-1].split('(')[-1]+'PATH')
if __name__=='__main__':
 fs=list(cases())
 if sys.argv[1]=='gen': print('\n'.join(map(str,fs)))
 if sys.argv[1]=='run':
  tools={'f676':os.environ['F676'],'cpp':os.environ['CPP']}
  rows=[]
  for f in fs:
   row={'case':f.stem,'src':probe(f)}
   for key,tool in tools.items():
    out=Path(str(f)+'.'+key); proc=subprocess.run([tool,'--force-rpath','--set-rpath',path_text,'--output',out,f],capture_output=True,text=True)
    row[key]={'rc':proc.returncode,'err':proc.stderr.strip(),'read':probe(out) if proc.returncode==0 else None}
   out=Path(str(f)+'.acf1')
   if out.exists():row['acf1']=probe(out)
   rows.append(row)
  (D/'results.json').write_text(json.dumps(rows,indent=2)+'\n')
  for r in rows:print(r['case'],[(k,v['sha'][:8],v['call'],v['mode']) for k,v in [('src',r['src']),('f676',r['f676']['read']),('cpp',r['cpp']['read']),('acf1',r.get('acf1'))] if v])
