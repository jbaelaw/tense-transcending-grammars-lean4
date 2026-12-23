"""Recheck the TTG 2–4 addendum, including the original v5 theorem roots."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SAVED = ROOT / "verification" / "questions"
ENV = dict(os.environ)
ENV.pop("LEAN_PATH", None)
ENV.setdefault("LEAN_NUM_THREADS", "1")


def require(check, description):
    if not check:
        raise SystemExit("Check failed: " + description)


def digests():
    manifest = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    for entry in manifest:
        sha, path = entry.split("  ", 1)
        require(hashlib.sha256((ROOT/path).read_bytes()).hexdigest() == sha, path)
    print(len(manifest), "file hashes verified", flush=True)


def invoke(dest, name, *argv):
    print(" ".join(argv), flush=True)
    with (dest/name).open("wb") as f:
        code = subprocess.call(argv, cwd=ROOT, env=ENV, stdout=f, stderr=subprocess.STDOUT)
    if code:
        print((dest/name).read_text()[-6000:], file=sys.stderr)
        raise SystemExit(code)


def inspect(log):
    modules = (SAVED/"modules.txt").read_text().splitlines()
    scope = json.loads((SAVED/"scope.json").read_text())
    require(len(set(modules)) == len(modules), "distinct module names")
    for directory in ["Side", "UniformTests"]:
        selected = {x for x in modules if x.startswith(directory+".")}
        current = {directory+"."+p.stem for p in (ROOT/directory).glob("*.lean")}
        require(current == selected, "module inventory for " + directory)
        for source in current:
            path = ROOT/(source.replace(".", "/")+".lean")
            txt = path.read_text(encoding="utf-8")
            require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",txt), source)
    version = (log/"version.log").read_text()
    build = (log/"build.log").read_text()
    replay = (log/"kernel.log").read_text()
    require("version 4.36.0" in version, "Lean version")
    require("Build completed successfully" in build, "lake build")
    require("sorryAx" not in build and "declaration uses `sorry`" not in build, "no placeholder in build")
    require("Kernel replay passed." in replay, "empty kernel replay")
    require(f"Source modules: {len(modules)}\n" in replay, "module count")
    accepted = re.findall(r"^  kernel accepted (\S+)$", replay, re.M)
    expected = int(re.search(r"Theorem roots .*?: (\d+)", replay).group(1))
    require(len(accepted) == len(set(accepted)) == expected, "all replayed roots")
    reports = re.findall(r"^Axioms: #\[(.*?)\]", replay, re.M)
    for axioms in reports:
        require({a for a in axioms.split(", ") if a} <= {"Classical.choice","propext","Quot.sound"}, axioms)
    require(len(reports) >= 1+len(scope), "axiom audit count")
    for root,deps in scope.items():
        require(root in accepted,root)
        require("Root: "+root+" with " in replay,"dependency closure of "+root)
        block = replay.split("Root: "+root+" with ",1)[1].split("Root: ",1)[0]
        for dep in deps:
            require("  reached "+dep+"\n" in block,root+" → "+dep)
    print("Verified",len(modules),"modules,",len(accepted),"theorems including generated equations,",
          len(scope),"named addendum checks, and",len(reports),"axiom reports.")


if __name__ == "__main__":
    require(sys.argv[1:] in ([],["--saved"]), "optional argument --saved")
    digests()
    if sys.argv[1:] == ["--saved"]:
        inspect(SAVED)
    else:
        out = ROOT/".lake"/"questions-tests"
        out.mkdir(parents=True,exist_ok=True)
        invoke(out,"version.log","lean","--version")
        invoke(out,"build.log","lake","build")
        invoke(out,"kernel.log","lake","env","lean","-j1","-s65536","--run","Replay234.lean",
               "verification/questions/modules.txt")
        inspect(out)

