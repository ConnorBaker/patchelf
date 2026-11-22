from paired import *
def main():
 ctx=g/'operation-retention/contexts-c623';ref=load(study/'contexts-106c.json.gz')
 for name,editor in [('selected',selected),('candidate',ed)]:
  w=d/('ctx-'+name);w.mkdir()
  for f in ctx.glob('*.gz'):
   if f.name!='observations.json.gz':shutil.copyfile(f,w/f.name)
  txt=(ctx/'replay.py').read_text().replace("lean=os.environ['LEAN']","lean="+repr(str(editor))).replace("env['LEAN_PATH']=os.environ['LEAN_PATH']","").replace("lean,'--run',d/'MainOnly.lean',","lean,").replace("assert got==json.loads(gzip.decompress((p/'observations.json.gz').read_bytes()))","(p/'records.json').write_text(json.dumps(got))")
  (w/'replay.py').write_text(txt);sp.run([sys.executable,'-B',w/'replay.py'],stdout=sp.DEVNULL,check=True);v=load(w/'records.json');v[0]['candidate']=(d/'rev').read_text().strip() if name=='candidate' else '92d3438f49baacc790ba956b413263961a70aa20'
  put('contexts-'+name+'.json.gz',v)
if __name__=='__main__':main()

