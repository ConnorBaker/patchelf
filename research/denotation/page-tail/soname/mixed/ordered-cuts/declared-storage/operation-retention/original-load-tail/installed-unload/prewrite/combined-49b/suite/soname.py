from paired import *
import base64,struct,tarfile,runpy
def main():
 q=g/'operation-retention/original-load-tail/installed-unload/prewrite'
 base=load(q/'selector-results.json.gz');ns={'prior':runpy.run_path(str(q/'replay.py')),'libz':Path('/usr/lib/aarch64-linux-gnu/libz.so.1.3'),'here':q,'receipt':base,'hashbytes':h,'json':json,'gzip':gzip,'base64':base64,'tarfile':tarfile,'struct':struct}
 text=(q/'selector-replay.py').read_text();exec(text[text.index('def fixtures(w):'):text.index('def build(w, variant):')],ns)
 w=d/'soname92';w.mkdir();ns['fixtures'](w);res={}
 for n,actions in base['normalCommands'].items():
  src=w/'bin'/n;before=suite.digest(src);assert before==base['inputs'][n];dst=w/'out';dst.write_bytes(b'sentinel');mtime=dst.stat().st_mtime_ns
  z=sp.run([selected,'--set-soname',base['request'],'--output',dst,src],capture_output=True);assert suite.digest(src)==before
  res[n]=dict(source=before,exit=z.returncode,stdout=z.stdout.decode(),stderr=z.stderr.decode(),output=suite.digest(dst),sentinel=dst.read_bytes()==b'sentinel',mtimeUnchanged=dst.stat().st_mtime_ns==mtime,prior7558=actions['set-soname']['baseline'],priorPost=actions['set-soname']['post'])
 put('selected-soname.json.gz',res)
if __name__=='__main__':main()

