"""Read the linked ELF64 version, relocation and search tables of this GNU package."""
import os
from pathlib import Path
import re
import subprocess


def read(file, flag):
    return subprocess.check_output(["readelf", "-W", flag, file], env={"PATH": os.defpath, "LC_ALL": "C"}, text=True)


def headers(file):
    entries = re.findall(r"\((NEEDED|RPATH|RUNPATH|SONAME)\).*?\[([^\]]*)\]", read(file, "-d"))
    return {kind: [value for k, value in entries if k == kind] for kind in ("NEEDED", "RPATH", "RUNPATH", "SONAME")}


def functions(file):
    r = r"^\s*(\d+):\s+([0-9a-f]+)\s+\d+ FUNC\s+GLOBAL\s+DEFAULT\s+(\S+)\s+(\S+)(?:\s+\((\d+)\))?\s*$"
    return {int(i): (int(value, 16), section, name, int(version) if version else None)
            for i, value, section, name, version in re.findall(r, read(file, "--dyn-syms"), re.M)}


def client(file, watched=None):
    dyn = headers(file)
    needed, = dyn["NEEDED"]
    paths = dyn["RUNPATH"] or dyn["RPATH"]
    dirs = paths[-1].split(":") if paths and paths[-1] else []
    relocation = re.findall(r"^\s*([0-9a-f]+)\s+([0-9a-f]+)\s+R_\w+_JUMP_SLOT\s+\S+\s+(\S+)", read(file, "-r"), re.M)
    if watched is not None:
        relocation = [r for r in relocation if r[2].split("@")[0] == watched]
    (slot, info, display), = relocation
    _, section, demand, index = functions(file)[int(info, 16) >> 32]
    assert section == "UND" and demand == display and index is not None
    symbol, version = demand.split("@")
    requirements = []
    current = None
    for line in read(file, "-V").splitlines():
        row = re.search(r"File:\s+(\S+)\s+Cnt:\s+(\d+)", line)
        if row:
            current = row[1]
            continue
        aux = re.search(r"Name:\s+(\S+)\s+Flags:\s+(\S+)\s+Version:\s+(\d+)", line)
        if aux:
            assert current is not None
            requirements.append((int(aux[3]), current, aux[1], aux[2]))
    decoded, = {(obj, name, flag) for i, obj, name, flag in requirements if i == index}
    owner, required, flags = decoded
    assert required == version and flags == "none"
    return {"slot": int(slot, 16), "needed": needed, "owner": owner, "symbol": symbol, "version": version,
            "other": [name for i, obj, name, flag in requirements if obj == owner and i != index and flag == "none"],
            "runpath": dirs, "inherit_rpath": not dyn["RUNPATH"], "needed_order": dyn["NEEDED"],
            "strong": [[obj, name] for _, obj, name, flag in requirements if flag == "none"]}


def provider(file):
    soname, = headers(file)["SONAME"]
    advertised = re.findall(r"Rev:\s+\d+.*?Index:\s+\d+\s+Cnt:\s+\d+\s+Name:\s+(\S+)", read(file, "-V"))
    defs = []
    for offset, section, name, _ in functions(file).values():
        if section != "UND" and "@" in name:
            symbol, version = name.replace("@@", "@").split("@")
            assert version in advertised
            defs.append([symbol, version, offset])
    return {"soname": soname, "versions": advertised, "definitions": defs}


def available(file, demand, objects, cwd):
    """Expand just this requester's ORIGIN and inspect actual file identities in order."""
    result = []
    for entry in demand["runpath"]:
        directory = Path(entry.replace("$ORIGIN", str(file.parent)))
        if not directory.is_absolute():
            directory = cwd / directory
        candidate = directory / demand["needed"]
        if candidate.is_file():
            obj, = [name for name, path in objects.items() if path.samefile(candidate)]
            result.append([entry, demand["needed"], obj])
    return result
