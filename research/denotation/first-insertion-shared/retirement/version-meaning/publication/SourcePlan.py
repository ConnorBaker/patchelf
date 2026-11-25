"""Apply the single source change; derive the optional historical proof client from that same source."""
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

PIN = "958969dbebf1fcd5821d190145b1abae2437980c895afddccf003a321b5caaa0"
NEW = "72045c6360929ef7cb36447b9b4967404b81bee3ab8f24446082431c32472629"
HERE = Path(__file__).resolve().parent


def product(frozen, target):
    assert sha256(frozen.read_bytes()).hexdigest() == PIN
    data = subprocess.check_output(["patch","--quiet","--output=-",str(frozen),str(HERE/"factored.patch")])
    assert sha256(data).hexdigest() == NEW
    target.write_bytes(data)


def materialize(editor, work):
    with TemporaryDirectory(prefix="callback-factor-comparison-") as temp:
        source = Path(temp)/"FirstRunpath.lean"
        product(editor/"Editor/FirstRunpath.lean",source)
        text = source.read_text()
    start = text.index("namespace CallbackSource")
    end = text.index("end CallbackSource",start)
    opens = ("import Editor.FirstRunpath\nimport Batteries.Tactic.OpenPrivate\nopen Editor Header Dynamic FirstRunpath\n"
             "open private only from Editor.FirstRunpath\n")
    (work/"CallbackPlan.lean").write_text(opens+text[start:end]+(HERE/"historical.lean.in").read_text())
