import pathlib,subprocess,json,hashlib,os,time
w=pathlib.Path(__file__).resolve().parent
inputs=[pathlib.Path('/tmp/patchelf-stripped-true-runtime/original-true'),pathlib.Path('/tmp/patchelf-stripped-true-runtime/edited-true'),pathlib.Path('/tmp/patchelf-stripped-remove-iDDkRBOF/real-fixtures-znw0yjtx/stripped-true.elf')]
cmd=['/tmp/patchelf-lean-toolchains/lean-4.36.0-rc2-linux_aarch64/bin/lake','env','lean','--run',str(w/'RuntimeGOTMain-jg1afbbh/RuntimeGOTMain.lean'),*map(str,inputs)]
env=dict(os.environ,LEAN_PATH=str(w/'imports'))
for k in ['LD_PRELOAD','LD_AUDIT','LD_LIBRARY_PATH']:env.pop(k,None)
t=time.monotonic();p=subprocess.run(cmd,cwd='/home/connorbaker/Packages/mathlib4',env=env,capture_output=True,text=True)
(w/'replay.stdout').write_text(p.stdout);(w/'replay.stderr').write_text(p.stderr)
r={'command':cmd,'cwd':'/home/connorbaker/Packages/mathlib4','relevant_environment':{'LEAN_PATH':env['LEAN_PATH']},'exit':p.returncode,'seconds':time.monotonic()-t,'inputs':[{ 'path':str(x),'sha256':hashlib.sha256(x.read_bytes()).hexdigest()} for x in inputs],'stdout':p.stdout,'stderr':p.stderr,'scope':'Actual Lean file-view observer; no ELF execution or loader/protection/full Effect claim.'}
(w/'replay.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2));assert p.returncode==0 and not p.stderr
