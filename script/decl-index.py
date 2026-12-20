#!/usr/bin/env python3
"""Write the index that turns the "Lean" links of the blueprint into links to the source.

The web blueprint links every declaration to <dochome>/find/#doc/<Name>, the address of
doc-gen4's API documentation, which this project does not build (it would contain all of
Mathlib). home_page/docs/find/index.html stands in for it: it looks the name up in the
index written here and forwards to the declaration in the source code on GitHub.

Usage:
  lake build :blueprintJson
  python3 script/decl-index.py <output.json> [--source-url URL] [--check FILE]

Options:
  --source-url URL  Address of the source tree, without a trailing slash; a declaration is
                    linked as URL/<path>#L<first>-L<last>. Default: the repository named by
                    \\github{...} in blueprint/src/web.tex, on the branch `main`.
  --check FILE      A list of declaration names, one per line (blueprint/lean_decls, written
                    by `leanblueprint web`): fail if one of them is not in the index.

Input: .lake/build/blueprint/module/**/*.json, written by `lake build :blueprintJson`
(LeanArchitect). Only the module name and the line numbers are used; the absolute paths in
those files are not copied.
"""

import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def default_source_url() -> str:
    web = (ROOT / "blueprint" / "src" / "web.tex").read_text(encoding="utf-8")
    m = re.search(r"^\\github\{([^}]*)\}", web, flags=re.M)
    if not m or "OWNER" in m.group(1):
        sys.exit("decl-index: no repository in blueprint/src/web.tex (\\github{...}); pass --source-url")
    return m.group(1).rstrip("/") + "/blob/main"


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("output")
    ap.add_argument("--source-url")
    ap.add_argument("--check")
    args = ap.parse_args()

    data_dir = ROOT / ".lake" / "build" / "blueprint" / "module"
    files = sorted(data_dir.rglob("*.json"))
    if not files:
        sys.exit(f"decl-index: no JSON files in {data_dir}; run: lake build :blueprintJson")

    decls = {}
    for f in files:
        for item in json.loads(f.read_text(encoding="utf-8")):
            if item.get("type") != "node":
                continue
            node = item["data"]
            loc = node.get("location")
            if not node.get("name") or not loc:
                continue
            path = loc["module"].replace(".", "/") + ".lean"
            if not (ROOT / path).is_file():
                continue  # a declaration of a dependency: it has no file in this repository
            decls[node["name"]] = [path, loc["range"]["pos"]["line"], loc["range"]["endPos"]["line"]]

    if args.check:
        wanted = [line.strip() for line in Path(args.check).read_text(encoding="utf-8").splitlines() if line.strip()]
        missing = [name for name in wanted if name not in decls]
        if missing:
            sys.exit(f"decl-index: {len(missing)} declaration(s) of {args.check} have no position: "
                     + ", ".join(missing[:5]) + (" ..." if len(missing) > 5 else ""))

    out = Path(args.output)
    out.parent.mkdir(parents=True, exist_ok=True)
    index = {"source": (args.source_url or default_source_url()).rstrip("/"), "decls": dict(sorted(decls.items()))}
    out.write_text(json.dumps(index, ensure_ascii=False, separators=(",", ":")) + "\n", encoding="utf-8")
    print(f"decl-index: {len(decls)} declarations -> {out}", file=sys.stderr)


if __name__ == "__main__":
    main()
