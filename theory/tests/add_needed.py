"""Observe dependency order by resolving one import from competing providers."""
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from needed_version import upstream
from table_extent import COMMAND, ENV, run, tags


def exercise(tool, directory):
    directory.mkdir()
    original = directory/"main"
    def provider(name, result):
        run("cc","-nostdlib","-shared","-fPIC","-Wl,-soname,"+name,
            "-x","c","-","-o",directory/name,input=f"int answer(void){{return {result};}}".encode())
    provider("base.so",46)
    provider("bar.so",97)
    provider("a.so",81)
    run("cc","-fPIE","-pie","-Wl,-rpath,$ORIGIN,--spare-dynamic-tags=5",
        "-x","c","-","-L"+str(directory),"-l:base.so","-o",original,
        input=b"extern int answer(void); int main(void){return answer();}")
    bare = tags(original)[0]
    assert bare == [b"base.so", b"libc.so.6"]
    out = directory/"out"
    def loaded(file):
        return subprocess.run([file],capture_output=True,env=ENV | {"LD_BIND_NOW":"1"}).returncode
    assert loaded(original) == 46
    argument = directory/"argument"
    argument.write_bytes(b"bar.so")
    def edit(*args, source=original):
        printed = run(tool,"--print-needed",*args,"--output",out,source).stdout
        assert printed == b"".join(name+b"\n" for name in tags(source)[0])
        return tags(out)[0], loaded(out)
    assert edit("--add-needed","@"+str(argument)) == ([b"bar.so",*bare],97)
    first = out.read_bytes()
    quiet = run(tool,"--add-needed","bar.so","--output",out,original)
    assert quiet.stdout == b"" and out.read_bytes() == first
    (directory/"bar.so").rename(directory/"withheld")
    assert loaded(out) == 127 and loaded(original) == 46
    (directory/"withheld").rename(directory/"bar.so")
    added = directory/"added"
    shutil.copy2(out,added)
    assert edit("--remove-needed","bar.so",source=added) == (bare,46)
    assert edit("--add-needed","bar.so","--add-needed","a.so","--add-needed","bar.so") == ([b"a.so",b"bar.so",*bare],81)
    assert edit("--add-needed","base.so") == ([b"base.so",*bare],46)
    for opts in [("--add-needed","bar.so","--remove-needed","bar.so"),
                 ("--remove-needed","bar.so","--add-needed","bar.so")]:
        assert edit(*opts,source=added) == ([b"bar.so",*bare],97)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-add-") as temp:
        work = Path(temp)
        exercise(upstream(work),work/"reference")
        exercise(COMMAND,work/"lean")
