"""Materialize source fixtures before running the original and changed editors."""
import argparse, gzip, hashlib, pathlib, subprocess
p = argparse.ArgumentParser()
for name in ['repo','stage','upstream','objcopy']: p.add_argument('--'+name,required=True,type=pathlib.Path)
a = p.parse_args(); d=a.stage.resolve(); d.mkdir(exist_ok=True,parents=True)
stem='research/production-cli-parity/foreign-official-mips-pages/mode-only/native-799efe3a/'
for name,blob in [('free','fixtures/free.elf.gz'),('archived','named-cache.elf.gz')]:
    (d/name).write_bytes(gzip.decompress(subprocess.check_output(['git','-C',a.repo,'show','c72091d75:'+stem+blob])))
subprocess.run([a.objcopy,'--strip-symbol','__abi_tag',d/'free',d/'free-gnu'],check=True)
for src,edit,cache in [('free','edited','independent'),('free-gnu','edited-gnu','prepared-cache')]:
    subprocess.run([a.upstream,'--force-rpath','--set-rpath','$ORIGIN/libs','--output',d/edit,d/src],check=True)
    subprocess.run([a.upstream,'--build-resolution-cache','--output',d/cache,d/edit],check=True)
for f,digest in [('archived','7977ca7480baa71e608a652673a4daa3f3a7814644ce015bfcd4bbb47919562c'),('independent','a538a65f33e5a7cf6bfc5da69b3d27427a1831b323bc143a5b3893756b0ff6d0'),('prepared-cache','6f67525449d385128c002688da9db27ea9861ab638125b36c1373eadc984cbcd')]:
    assert hashlib.sha256((d/f).read_bytes()).hexdigest()==digest,f
    subprocess.run([a.upstream,'--set-rpath','$ORIGIN/libs','--output',d/(f+'.29'),d/f],check=True)
