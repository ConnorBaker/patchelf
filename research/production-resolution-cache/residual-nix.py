"""Register the output bytes with an independently admissible store hash."""
import os
from pathlib import Path
import subprocess


def registrar(root):
    root.mkdir()
    env = {"PATH":os.environ["PATH"], "LC_ALL":"C", "NIX_REMOTE":"local",
           "NIX_CONFIG":"sandbox = false\nbuild-users-group =\nsubstituters =\n"}
    for key, d in [("HOME","home"),("NIX_STORE_DIR","store"),("NIX_STATE_DIR","state"),
                   ("NIX_LOG_DIR","log"),("NIX_CONF_DIR","conf"),("XDG_CACHE_HOME","cache")]:
        (root/d).mkdir()
        env[key] = str(root/d)
    def nix(*args):
        return subprocess.run(args,env=env,check=True,capture_output=True,text=True).stdout.strip()
    marker = root/"cache-storage-marker"
    marker.write_text("Independent admitted package reference\n")
    target = nix("nix-store","--add",marker)
    expr = root/"scan.nix"
    expr.write_text('''{ file, target, admit }: derivation {
      name = "residual"; system = builtins.currentSystem; builder = "/bin/sh";
      args = [ "-c" "/bin/cp $package $out" ];
      package = builtins.path { path = /. + file; name = "elf"; };
      candidate = if admit then builtins.storePath target else "";
    }''')
    def register(file, admit=True):
        drv = nix("nix-instantiate","--eval-store","local",expr,"--argstr","file",file,
                  "--argstr","target",target,"--arg","admit","true" if admit else "false")
        assert (target in nix("nix-store","-q","--requisites",drv).splitlines()) == admit
        out = Path(nix("nix-store","--realise",drv))
        assert out.read_bytes() == file.read_bytes()
        refs = set(nix("nix-store","-q","--references",out).splitlines())
        assert refs <= {target}
        return target in refs
    return Path(target).name[:32].encode(), register
