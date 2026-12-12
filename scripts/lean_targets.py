"""Use the same Lean name spelling in CI, cache warming and receipt checks."""
import re
import sys


def lean_name(module):
    return ".".join(f"«{part}»" if "-" in part else part for part in module.split("."))


def lake_target(target):
    # Lake's ordinary target parser treats a dotted name with '-' as one
    # component. The explicit module parser understands escaped components.
    name, sep, facet = target.partition(":")
    if "-" not in name:
        return target
    return "+" + lean_name(name.lstrip("+")) + sep + facet


if __name__ == "__main__":
    for target in sys.argv[1:]:
        if not re.fullmatch(r"\+?[\w]+(?:\.[\w-]+)*(?::[\w.-]+)?", target):
            raise SystemExit("Invalid cache target")
        print(lake_target(target))
