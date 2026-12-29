"""Run the six exact examples on fresh copies, including certificate regeneration."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PROGRAMS = ("relation", "realizations", "pulses", "jets", "tensors", "lie")
CERT = "lie-witness.json"


def exercise(directory, name, *args):
    p = subprocess.run([sys.executable, "-B", name+".py", *args], cwd=directory,
                       env=dict(os.environ, PYTHONHASHSEED="0", OPENBLAS_NUM_THREADS="1",
                                OMP_NUM_THREADS="1", PYTHONIOENCODING="utf-8"),
                       capture_output=True, text=True)
    if p.returncode or p.stderr:
        raise SystemExit(f"{name}.py returned {p.returncode}\n{p.stdout}\n{p.stderr}")
    return p.stdout


def main():
    if not __debug__:
        raise RuntimeError("Run without optimization flags")
    work = ROOT/".work"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="examples-", dir=work) as d:
        target = Path(d)
        for f in [n+".py" for n in PROGRAMS]+[CERT]:
            shutil.copyfile(ROOT/"checks"/f, target/f)
        for name in PROGRAMS:
            print("Running", name+".py", flush=True)
            result = exercise(target, name)
            print(result, end="", flush=True)
        data = (ROOT/"checks"/CERT).read_bytes()
        assert (target/CERT).read_bytes() == data
        # Regenerate only on the scratch copy. --emit also replays its words.
        rerun = exercise(target, "lie", "--emit")
        assert result == rerun and (target/CERT).read_bytes() == data
        print("Regenerated Lie certificate matches. SHA256", hashlib.sha256(data).hexdigest())
    print("All six finite example checks passed.")


if __name__ == "__main__":
    main()
