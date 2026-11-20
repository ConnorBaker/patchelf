import argparse
import json
import re
from pathlib import Path
from cost import count

def measure(project, start, search):
    research, product, external = {}, set(), set()
    def visit(name):
        if name.startswith("Init"):
            return
        if name.startswith("Patchelf."):
            product.add(name)
            setup = project / ".lake/build/ir" / (name.replace(".", "/") + ".setup.json")
            for dep in json.loads(setup.read_text())["importArts"]:
                (product if dep.startswith("Patchelf.") else external).add(dep)
            return
        if name in research:
            return
        f = next((d / (name + ".lean") for d in search if (d / (name + ".lean")).is_file()), None)
        if f is None:
            raise ValueError(name)
        research[name] = f
        for dep in re.findall(r"^(?:public )?import ([\w.]+)", f.read_text(), re.MULTILINE):
            visit(dep)
    for name in start:
        visit(name)
    def paths(names, prefix):
        return [prefix / (n.replace(".", "/") + ".lean") for n in sorted(names)]
    return dict(research=count(research.values()), research_names=sorted(research),
                product=count(paths(product,project)), cli=count(paths(external,project/".lake/packages/Cli")))

if __name__ == "__main__":
    p = argparse.ArgumentParser()
    for arg in ("old_project", "new_project", "research"):
        p.add_argument(arg, type=Path)
    a = p.parse_args()
    inst=a.research/"installed-nix-version-needs/new-spelling"
    here=Path(__file__).parent
    dirs=[here,inst/"typed-fitting",inst/"version-slot/encode-pool-factor",a.research/"verdef-cleanup"]
    print(json.dumps({"typed_9e":measure(a.old_project,["PhysicalSlot"],dirs),
                      "direct_d18":measure(a.new_project,["Assigned"],dirs),
                      "direct_with_generic_spelling":measure(a.new_project,["Assigned","FirstNul"],dirs)},indent=2))
