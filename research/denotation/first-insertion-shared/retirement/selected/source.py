"""Replay source-derived numeric writes through the ordinary in-place file command."""
import shutil
import subprocess


def compare(work, model, editor, previous, env, package, candidates):
    elf = work/"client"
    assert (work/"installed/private"/package["soname"]).is_file()
    library = "-l:" + package["soname"]
    result = {}
    for alignment, spare in ((8,0), (256,0), (256,1)):
        (work/"layout.ld").write_text(f"SECTIONS {{ .dynamic ALIGN({alignment}) : {{ *(.dynamic) }} }} INSERT AFTER .fini_array;\n")
        package["run"]("cc", "-no-pie", "-fno-pie", "-O0", "-fuse-ld=bfd", f"-Wl,--spare-dynamic-tags={spare}",
                       "-Wl,-T,layout.ld", "client.c", "-Linstalled/private", library, "-o", elf.name, cwd=work)
        name = f"align-{alignment}-spare-{spare}"
        assert package["sha"](elf) == candidates["cases"][name]["original"]
        sources = {"original":elf}
        path = work/"installed/path"
        package["run"](editor, *package["path"], "--output", path, elf)
        sources["after_path"] = path
        if (alignment,spare)==(256,0):
            for before in (16,12):
                at = work/f"subscriber-{before}"
                package["add_subscriber"](elf, at, before)
                sources[f"subscriber-{before}"] = at
        for stage, source in sources.items():
            predicted = work/"prediction"
            pred = subprocess.run(["lean", model], cwd=work, env=env | {"PREFIX_INPUT":str(source),
                                  "PREFIX_PREDICTION":str(predicted)}, capture_output=True)
            assert not pred.returncode and not pred.stderr, pred
            offered = pred.stdout.strip() != b"unavailable"
            record = {"input":package["sha"](source), "prediction":package["sha"](predicted) if offered else None,
                      "scheduled_writes":int(pred.stdout) if offered else None}
            for keep in (False,True):
                flags = (["--no-clobber-old-sections"] if keep else []) + ["--no-default-lib"]
                for role, binary in (("previous", previous), ("candidate", editor)):
                    target = work/(role+"-in-place")
                    shutil.copyfile(source,target)
                    proc = package["run"](binary, *flags, target, check=False)
                    if proc.returncode:
                        assert target.read_bytes() == source.read_bytes() and proc.returncode == 1
                    record[f"{role}_{'keep' if keep else 'ordinary'}"] = {"exit":proc.returncode,"file":package["sha"](target)}
                def emitted(role):
                    return record[f"{role}_{'keep' if keep else 'ordinary'}"]
                if not emitted("previous")["exit"]:
                    assert emitted("previous") == emitted("candidate")
                if offered:
                    assert not emitted("candidate")["exit"]
                    if emitted("previous")["exit"]:
                        assert package["sha"](target) == package["sha"](predicted)
            result[name+"/"+stage] = record
    assert result["align-256-spare-0/original"]["scheduled_writes"] == 9
    assert result["align-256-spare-0/after_path"]["scheduled_writes"] == 9
    assert result["align-256-spare-0/subscriber-16"]["prediction"] is None
    assert result["align-256-spare-0/subscriber-12"]["scheduled_writes"] == 9
    one = result["align-256-spare-1/original"]
    assert one["previous_ordinary"]["exit"] == 0 and one["candidate_ordinary"]["file"] != one["prediction"]
    assert one["previous_keep"]["exit"] == 1 and one["candidate_keep"]["file"] == one["prediction"]
    return result


def capacity(work, editor, previous, package):
    """Cross joint argv with each genuine intermediate at one and two rows of room."""
    result = {}
    library = "-l:" + package["soname"]
    for gap, expression in ((16,"ALIGN(8)+16"), (32,"ALIGN(256)-208")):
        (work/"layout.ld").write_text(f"SECTIONS {{ .dynamic {expression} : {{ *(.dynamic) }} }} INSERT AFTER .fini_array;\n")
        src = work/"client"
        package["run"]("cc","-no-pie","-fno-pie","-O0","-fuse-ld=bfd","-Wl,--spare-dynamic-tags=0",
            "-Wl,-T,layout.ld","client.c","-Linstalled/private",library,"-o",src.name,cwd=work)
        layout = package["geometry"](src)
        assert layout["gap"] == gap and layout["spare_rows"] == 0
        case = dict(original=package["sha"](src), expression=expression, layout=layout)
        path, flag = package["path"], package["flags"]
        for role, binary in (("previous",previous), ("candidate",editor)):
            operations = {}
            for name, steps in (("path",[path]), ("flag",[flag]), ("both",[path+flag]), ("reverse",[flag+path]),
                                ("path_flag",[path,flag]), ("flag_path",[flag,path])):
                source = src
                results = []
                for i, argv in enumerate(steps):
                    dst = work/"installed"/("step" + str(i))
                    action = package["invoke"](binary, source, dst, argv)
                    results.append(action)
                    if "error" in action: break
                    source = dst
                operations[name] = results
            case[role] = operations
        for name, actions in case["candidate"].items():
            assert ("file" in actions[-1]) == (name in ("path","flag") or gap == 32)
            if name in ("path_flag","flag_path"): assert len(actions) == 2 and "file" in actions[0]
            if "file" in actions[-1]:
                count = 1 if name in ("path","flag") else 2
                assert actions[-1]["geometry"]["va"] == layout["va"]-16*count
        result[str(gap)] = case
    return result
