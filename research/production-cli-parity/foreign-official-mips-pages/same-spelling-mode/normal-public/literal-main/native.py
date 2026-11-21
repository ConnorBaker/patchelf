import hashlib,json,os,pathlib,subprocess,sys,tempfile
archive,inputs,predicted=map(pathlib.Path,sys.argv[1:]);sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
rows=[]
with tempfile.TemporaryDirectory() as directory:
 binary=pathlib.Path(directory)/'editor'
 with binary.open('wb') as f: subprocess.run(['zstd','-dc',archive],stdout=f,check=True)
 binary.chmod(0o755)
 digest=sha(binary);assert digest=='9dd83a9b984a37dd32a8ead175d4e5bd6e405da4a9c9d382165d7483ace3a54f'
 for source in (inputs/'fixtures/free.elf',inputs/'special/split-order'):
  original=sha(source)
  for force in (False,True):
   expected=predicted/(source.name+str(force).lower())
   for debug in (False,True):
    dest=pathlib.Path(directory)/'new output';env=dict(os.environ);env.pop('PATCHELF_DEBUG',None)
    if debug:env['PATCHELF_DEBUG']=''
    args=(['--force-rpath'] if force else [])+['--output',str(dest),'--set-rpath','/nonexistent',str(source)]
    proc=subprocess.run([binary,*args],env=env,capture_output=True)
    assert proc.returncode==0 and dest.read_bytes()==expected.read_bytes() and sha(source)==original and os.access(dest,os.X_OK)
    assert (b'processing' in proc.stderr)==debug
    rows.append(dict(input=source.name,original=original,force=force,debugEnvPresent=debug,output=sha(dest),chmodExecutable=True))
    dest.unlink()
 missingChmod=pathlib.Path(directory)/'no-chmod'
 expected=predicted/'free.elffalse'
 q=subprocess.run([binary,'--output',str(missingChmod),'--set-rpath','/nonexistent',str(inputs/'fixtures/free.elf')],env=dict(os.environ,PATH=''),capture_output=True)
 assert q.returncode==1 and missingChmod.read_bytes()==expected.read_bytes() and b'chmod' in q.stderr,(q.returncode,q.stderr)
 external=dict(exit=q.returncode,published=sha(missingChmod),stderrMentionsChmod=True)
 neg=subprocess.run([binary,'--output'],capture_output=True)
 assert neg.returncode==1 and neg.stderr==b'patchelf: missing argument\n'
print(json.dumps(dict(native=digest,runs=rows,externalFailure=external,negative=dict(exit=1,stderr=neg.stderr.decode())),indent=2))
