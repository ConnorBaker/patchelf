"""Extract just the verified PowerPC loader and libc from Bootlin's published release."""
from hashlib import file_digest
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.request import urlopen
import shutil
import sys
import tarfile

ID = 'powerpc-e300c3--uclibc--stable-2020.08-1'
URL = 'https://toolchains.bootlin.com/downloads/releases/toolchains/powerpc-e300c3/tarballs/' + ID
ARCHIVE = '1057b488623a80037558a1439555b1a15b25a4d7f42dc49d0169349592ad5b3e'
FILES = {'ld-uClibc-1.0.34.so': '988b3be07bd8c67552fbea36eecd6e962ef13f0cb59b69a3582eaa2791a03345',
         'libuClibc-1.0.34.so': '0f917435340ea264cd2c8475e59f1fda8c54dee874170e13085771fbb96559ac'}

def sha(p):
    with p.open('rb') as f:
        return file_digest(f, 'sha256').hexdigest()

def download(out):
    out.mkdir(parents=True, exist_ok=True)
    assert urlopen(URL + '.sha256').read().split()[0].decode() == ARCHIVE
    with TemporaryDirectory() as tmp:
        archive = Path(tmp) / 'toolchain.tar.bz2'
        with urlopen(URL + '.tar.bz2') as src, archive.open('wb') as f:
            shutil.copyfileobj(src, f)
        assert sha(archive) == ARCHIVE
        with tarfile.open(archive, 'r|bz2') as tar:
            for member in tar:
                p = Path(member.name)
                if member.isreg() and p.parent.parts[-2:] == ('sysroot', 'lib') and p.name in FILES:
                    with (out / p.name).open('wb') as f:
                        shutil.copyfileobj(tar.extractfile(member), f)
                    (out / p.name).chmod(0o755)
    assert all(sha(out / k) == v for k,v in FILES.items())

if __name__ == '__main__':
    download(Path(sys.argv[1]))
