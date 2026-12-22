"""Check the named claims against the article, target list and printed declarations."""
import json
from pathlib import Path

here = Path(__file__).resolve().parent
tex = (here.parent / "automorphisms.tex").read_text(encoding="utf-8")
statements = (here / "report/statements.txt").read_text(encoding="utf-8")
names = (here / "targets.txt").read_text(encoding="utf-8").splitlines()
claims = json.loads((here / "claims.json").read_text(encoding="utf-8"))
keys = {c["key"] for c in claims}

if len(keys) != len(claims) or len(keys) != 34 or len(names) != len(set(names)) or len(names) != 146:
    raise ValueError("Unexpected inventory or duplicate entries")

for c in claims:
    name = c["declaration"]
    if name not in names or name != "Fan." + c["key"] or "\n" + name + ".{" not in statements:
        raise ValueError(name)
    if not c["quote"] or c["quote"] not in tex or not c["statement"] or not c["assumptions"]:
        raise ValueError(c["key"])
    if not set(c["dependencies"]) <= keys or c["key"] in c["dependencies"]:
        raise ValueError(c["dependencies"])
    for ref in c["background"]:
        if "\\bibitem{" + ref + "}" not in tex:
            raise ValueError(ref)
print(f"Linked {len(keys)} claims to excerpts and checked the list of {len(names)} targets.")
