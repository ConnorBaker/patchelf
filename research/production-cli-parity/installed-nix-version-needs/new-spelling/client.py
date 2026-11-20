"""Observe the provider initialized by the installed Nix client."""
import os
from pathlib import Path
import re
import subprocess


def native(file, key, provider, nix_cli):
    directory = file.parent
    env = dict(os.environ)
    for name in ("LD_LIBRARY_PATH","LD_PRELOAD","LD_AUDIT","NIX_CONFIG","NIX_REMOTE","NIX_PATH","NIX_USER_CONF_FILES","NIX_CONF_DIR"):
        env.pop(name, None)
    env.update(LD_DEBUG="libs",HOME=str(directory),XDG_CACHE_HOME=str(directory/"cache"),XDG_STATE_HOME=str(directory/"state"),
               NIX_USER_CONF_FILES="/dev/null",NIX_CONF_DIR=str(directory/"no-conf"))
    exe = file
    if key=="lib":
        exe = nix_cli
        env["LD_PRELOAD"] = str(file)
    proc = subprocess.run([exe,"--extra-experimental-features","nix-command","--offline","--store","dummy://","store","info","--json"],
                          env=env,capture_output=True,text=True,timeout=90)
    paths = re.findall(r"calling init: ([^\n]+)", proc.stderr)
    return proc.returncode, proc.stdout.strip(), any(Path(s.strip()) == directory/"providers"/provider.name for s in paths)
