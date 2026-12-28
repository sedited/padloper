import json
import sys
from pathlib import Path


def place(what, usual=None):
    file = Path.cwd() / "padloper.json"
    if not file.is_file():
        raise SystemExit(f"{file} is not there: it says where the project has its adapters, corpus, out and settings")
    named = json.loads(file.read_text())
    return usual if usual and what not in named else (file.parent / named[what]).resolve()


if __name__ == "__main__":
    print(*map(place, sys.argv[1:]), sep="\n")
