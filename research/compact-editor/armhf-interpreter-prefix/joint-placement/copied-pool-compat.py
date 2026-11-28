"""Kernel-check the old default computation in the patched trial, or reconstruct the first prototype."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
root = here.parents[3]
rev = "61bba2915"
source = "theory/ElfTheory/FirstPath.lean"
publication = "theory/ElfTheory/FirstPathPublication.lean"


def before(path):
    return subprocess.check_output(["git", "-C", root, "show", rev + ":" + path]).decode()


def between(text, start, end):
    at = text.index(start)
    return text[at:text.index(end, at)]


def compatibility(trial, mapped=False):
    old = before(source)
    new = (trial/source).read_text()
    # The retained calculations in the legacy check share the unchanged representations.
    pairs = [("def Plan.payload", "def Plan.sections"),
             ("def Plan.appended", "private def pool?")]
    if mapped:
        pairs = [("def Plan.raw", "private def pool?")]
    for start, end in pairs + [
                       ("private def pool?", "private def regions"),
                       ("def original?", "/-- The old DYNAMIC")]:
        assert between(new, start, end).replace("Plan src name c)", "Plan src name)") == between(old, start, end)
    text = "import ElfTheory.FirstPathPublication\nnamespace ElfTheory.FirstPath.Compatible\nopen Editor Editor.Header\n"
    if mapped:
        text += """example (p : Plan src name) : p.after =
    FirstPathSource.active p.original.rows p.va p.payload.size p.pool.file.len ++ [(0,p.term)] := rfl
example (p : Plan src name) : p.payload = p.pool.file.bytes src ++ name.push 0 := rfl
example (p : Plan src name) : p.tailArea = Area.mk (p.pos+p.payload.size) p.tail.file.len := rfl
example (p : Plan src name) : p.labelArea =
    (if p.labels = p.pool then ⟨p.pos,p.payload.size⟩ else if p.tail = p.labels then p.tailArea else p.labels.file) := rfl
example (p : Plan src name) : p.appended =
    (ByteArray.mk (Array.replicate (p.pos-src.size) (0 : UInt8)) ++ p.payload) ++ p.tail.file.bytes src := rfl
"""
    text += between(old, "private def regions", "/-- Every original pathname reader")
    # Recover the pre-change expected directories, including the old optional failures.
    match = between(old, "def Plan.Matches", "abbrev Result").replace("Plan.Matches", "matchesOld")
    match = match.replace("p.Matches f", "matchesOld p f").replace("Plan.Published", "publishedOld")
    match = match.replace("f.root.programs = p.programs", "f.root.programs = p.loc.programs")
    sections = between(old, ":= p.original.root.sections.map", "def Plan.appended")[3:].strip()
    text += match.replace("f.root.sections = p.sections", "f.root.sections = (" + sections + ")")
    text += between(old, "abbrev Result", "theorem candidate_from").replace("p.Published", "publishedOld p").replace("p.Matches f", "matchesOld p f")
    text += between(old, "def choose?", "theorem choose_publishes") + between(old, "def set?", "theorem set_from")
    text += "\nset_option maxHeartbeats 2000000 in\ntheorem same (src name : ByteArray) (force : Bool) : set? src name force = FirstPath.set? src name force := by rfl\nend ElfTheory.FirstPath.Compatible\n"
    with TemporaryDirectory(prefix="patchelf-copied-pool-compat-") as work:
        model = Path(work)/"Compatible.lean"
        model.write_text(text)
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", model], cwd=trial/"theory", check=True)


def frozen(trial, dest):
    src = (trial/source).read_text().replace("(!pg || r.kind == 3) && r.base ==", "r.base ==")
    modified = between(src, "theorem candidate_from ", "/-- Try EOF")
    orig = before(source)
    src = src.replace(modified, between(orig, "theorem candidate_from ", "/-- Try EOF"))
    pub = (trial/publication).read_text()
    old = before(publication)
    pub = pub.replace(between(pub, "theorem Rebind.pageOwner ", "/-- A fitting or representable path"),
                      between(old, "/-- The selected extension preserves", "/-- A fitting or representable path"))
    for name, data, short in [
            ("FirstPath.lean", src, "dc04c8d829d5"), ("FirstPathPublication.lean", pub, "d2b1694f7cec"),
            ("Probe.lean", (here/"CopiedPoolPrefix.lean").read_text(), "3dfe1f400cd9")]:
        assert sha256(data.encode()).hexdigest().startswith(short), name
        with (dest/name).open("x") as out:
            out.write(data)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("trial", type=Path, help="private build with copied-pool.patch applied")
    p.add_argument("--mapped", action="store_true", help="check the additional no-role specializations in mapped-intervals.patch")
    p.add_argument("--frozen", type=Path, help="existing empty directory for the three original probe sources")
    args = p.parse_args()
    if args.frozen is None:
        compatibility(args.trial.resolve(), args.mapped)
    else:
        frozen(args.trial, args.frozen)
