"""Measure registered Nix closure and execution in a disposable private store."""

import os
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FIXTURE = runpy.run_path(str(HERE.parent / "replay.py"))


def collect(work, tools, scanner):
    # A custom store directory keeps logical paths, actual files, DB, GC
    # roots and logs inside the experiment. The host /nix/store is read-only.
    root = work / "private"
    root.mkdir()
    for n in ["store", "state", "log", "conf", "cache", "home", "roots"]:
        (root / n).mkdir()
    config = "sandbox = false\nbuild-users-group =\nsubstituters =\nkeep-outputs = false\nkeep-derivations = false\n"
    environment = {
        "PATH": os.environ["PATH"],
        "HOME": str(root / "home"),
        "XDG_CACHE_HOME": str(root / "cache"),
        "NIX_STORE_DIR": str(root / "store"),
        "NIX_STATE_DIR": str(root / "state"),
        "NIX_LOG_DIR": str(root / "log"),
        "NIX_CONF_DIR": str(root / "conf"),
        "NIX_REMOTE": "local",
        "NIX_CONFIG": config,
        "LANG": "C",
    }

    def nix(cmd, *args):
        return subprocess.check_output(
            [tools / cmd, *args], env=environment, stderr=subprocess.PIPE, text=True
        ).strip()

    def consume(mode, subject, provider):
        proc = subprocess.run(
            [
                sys.executable,
                HERE / "consumer.py",
                mode,
                subject,
                provider.parent,
                "provider",
                "lib/token.so",
            ],
            text=True,
            capture_output=True,
        )
        return {"exit": proc.returncode, "lines": proc.stdout.strip().splitlines()}

    nix("nix-store", "--init")
    source = root / "provider"
    source.mkdir()
    (source / "lib").mkdir()
    subprocess.run(
        [
            "cc",
            "-shared",
            "-fPIC",
            "-nostdlib",
            "-Wl,--build-id=none",
            "-xc",
            "-",
            "-o",
            source / "lib/token.so",
        ],
        input="int package_result(void) { return 917; }",
        text=True,
        check=True,
    )
    provider = Path(nix("nix-store", "--add", source))
    assert provider.parent == root / "store" and provider.name.endswith("-provider")
    key = provider.name[:32]
    _, _, _, va = FIXTURE["make"](work, 0, True, provider)
    original, _, _, fixed = FIXTURE["make"](work, va, True, provider)
    assert va == fixed and original.count(key.encode()) == 1
    _, flat = FIXTURE["image"](
        original, FIXTURE["TEST"], old_spelling=(str(provider) + "/lib").encode() + b"\0"
    )
    split = FIXTURE["split_file"](flat, va)
    derivation = root / "build.nix"
    derivation.write_bytes((HERE / "build.nix").read_bytes())
    outputs = {}
    checks = {}

    def build(mode, data, directory=False):
        subject = root / (mode + ".so")
        subject.write_bytes(data)
        args = [
            "--arg",
            "package",
            str(subject),
            "--arg",
            "provider",
            str(source),
            "--argstr",
            "label",
            mode + "-subject",
        ]
        if directory:
            args += ["--arg", "directory", "true"]
        drv = Path(nix("nix-instantiate", derivation, *args))
        # Both builders receive the *same* genuine provider store path, so
        # absence from the result cannot be caused by a missing scan candidate.
        assert provider.as_posix() in nix("nix-store", "--query", "--references", drv).splitlines()
        output = Path(
            nix("nix-store", "--realise", drv, "--add-root", root / "roots" / mode).splitlines()[-1]
        ).resolve()
        elf = output / "subject.so" if directory else output
        assert output.parent == root / "store" and elf.read_bytes() == data
        if directory:
            assert (output / "runtime-provider").read_text().splitlines() == [str(provider)]

        outputs[mode] = output
        scanned = subprocess.check_output([scanner, output, provider.name], text=True).splitlines()
        registered = nix("nix-store", "--query", "--references", output).splitlines()
        closure = nix("nix-store", "--query", "--requisites", output).splitlines()
        expect = mode == "affine" or directory
        assert scanned == ([provider.name] if expect else [])
        elf_refs = subprocess.check_output([scanner, elf, provider.name], text=True).splitlines()
        assert elf_refs == ([provider.name] if mode == "affine" else [])
        assert registered == ([str(provider)] if expect else [])
        assert (str(provider) in closure) == expect
        actual = consume("library", elf, provider)
        assert actual == {"exit": 0, "lines": [key, "917"]}
        checks[mode] = {
            "inputProvider": True,
            "outputReferences": [Path(s).name for s in registered],
            "outputClosure": [Path(s).name for s in closure],
            "packageScanner": scanned,
            "elfScanner": elf_refs,
            "available": actual,
        }

    # Two genuine providers have the same basename suffix and symbol. Change
    # only the split virtual hash bytes and verify the client selects the other.
    decoy = root / "other/provider"
    (decoy / "lib").mkdir(parents=True)
    subprocess.run(
        [
            "cc",
            "-shared",
            "-fPIC",
            "-nostdlib",
            "-Wl,--build-id=none",
            "-xc",
            "-",
            "-o",
            decoy / "lib/token.so",
        ],
        input="int package_result(void) { return 271; }",
        text=True,
        check=True,
    )
    alternate = Path(nix("nix-store", "--add", decoy))
    other_key = alternate.name[:32]
    assert alternate != provider and alternate.name.endswith("-provider")
    replacement = bytearray(split)
    elf = FIXTURE["Elf"](split)
    for i, (old, new) in enumerate(zip(key.encode(), other_key.encode())):
        (pos,) = [p[2] + va + i - p[3] for p in elf.ph if p[0] == 1 and p[3] <= va + i < p[3] + p[5]]
        assert replacement[pos] == old
        replacement[pos] = new
    variant = root / "alternative.so"
    variant.write_bytes(replacement)
    alternate_result = consume("library", variant, alternate)
    assert alternate_result == {"exit": 0, "lines": [other_key, "271"]}
    assert not subprocess.check_output([scanner, variant, provider.name, alternate.name])
    build("affine", flat)
    build("split", split)
    build("split-manifest", split, True)
    nix("nix-store", "--gc")
    assert provider.is_dir() and all(p.exists() for p in outputs.values())

    for role in ["split", "split-manifest"]:
        (root / "roots" / role).unlink()
    nix("nix-store", "--gc")
    assert provider.is_dir() and not outputs["split"].exists() and not outputs["split-manifest"].exists()
    from_affine = consume("library", outputs["affine"], provider)
    assert from_affine == {"exit": 0, "lines": [key, "917"]}

    # The manifest stands alone as a root. Its ELF equals the bare split
    # file byte-for-byte, so the additional reference comes from the manifest.
    build("split-manifest", split, True)
    (root / "roots/affine").unlink()
    nix("nix-store", "--gc")
    assert not outputs["affine"].exists() and not outputs["split"].exists() and provider.is_dir()
    from_bundle = consume("library", outputs["split-manifest"] / "subject.so", provider)
    assert from_bundle == {"exit": 0, "lines": [key, "917"]}

    # Repeat the same bare split realization, then withdraw the manifest root.
    # Neither the live consumer nor the input package nor an environment variable
    # is a GC root for this provider.
    build("split", split)
    (root / "roots/split-manifest").unlink()
    nix("nix-store", "--gc")
    assert not provider.exists() and not outputs["split-manifest"].exists() and outputs["split"].exists()
    assert nix("nix-store", "--query", "--references", outputs["split"]) == ""
    only = consume("bytes", outputs["split"], provider)
    missing = consume("library", outputs["split"], provider)
    assert only == {"exit": 0, "lines": [key]} and missing == {"exit": 44, "lines": [key]}
    return {
        "provider": provider.name,
        "alternateProvider": alternate.name,
        "alternateSelected": alternate_result,
        "nix": nix("nix-store", "--version"),
        "cases": checks,
        "gcWithAllRootsRetainedProvider": True,
        "affineExecutionAfterGC": from_affine,
        "gcWithOnlyManifestRetainedProvider": True,
        "manifestExecutionAfterGC": from_bundle,
        "gcWithOnlyBareSplitRetainedProvider": False,
        "splitAfterGC": {"returnsBytes": only, "loadsProvider": missing},
    }
