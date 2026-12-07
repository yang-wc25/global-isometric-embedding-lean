import os, json, hashlib, datetime, collections
from pathlib import Path

BASE = Path("/workspace/scratch/b4ae3891f810/recovery-20261207-04")
CORE = Path("/workspace/scratch/c07-recovery-20261207/r13-core-implicit-init-01")
OUT = BASE / "root-core-graph-reuse-01"
def read(path):
    fd = os.open(str(path), os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC)
    try:
        chunks = []
        while True:
            block = os.read(fd, 1048576)
            if not block:
                break
            chunks.append(block)
        return b"".join(chunks)
    finally:
        os.close(fd)
def identity(b):
    return dict(bytes=len(b), git=hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest(), sha256=hashlib.sha256(b).hexdigest())
def require(ok, reason):
    if not ok:
        raise ValueError(reason)
manifest_raw = read(CORE / "MANIFEST.json")
require(identity(manifest_raw) == dict(bytes=3016, git="1805c0b5b454d5622deccbd9a4ae82ce4e3b8dbd", sha256="ca62f016bea4399435fe99cc2f5c504ce53e3fad6c42c69891007244e46eab07"), "manifest identity")
manifest = json.loads(manifest_raw)
inputs = {}
def saved(name):
    raw = read(CORE / name)
    require(identity(raw) == manifest["files"][name], "saved identity " + name)
    inputs[name] = identity(raw)
    return raw
raw = saved("actual-core-source-and-ilean-1656.jsonl")
rows = [json.loads(line) for line in raw.splitlines()]
require(len(rows) == 1656, "row count")
source, ilean = {}, {}
edge_count = 0
for row in rows:
    require(len(row) == 7 and row[3] is True and row[4] is True, "modern/prelude source record")
    name, se, ie = row[0], row[5], row[6]
    require(name not in source, "duplicate vertex")
    require(all(len(e) == 4 and all(type(x) is bool for x in e[1:]) for e in se + ie), "flags")
    require([[e[0], not e[1], e[2], e[3]] for e in se] == ie, "ordered source/ilean mismatch " + name)
    source[name] = [e[0] for e in se]
    ilean[name] = [e[0] for e in ie]
    edge_count += len(se)
require(edge_count == 6772, "edge count")
require(all(v in source for vs in source.values() for v in vs), "missing target")
scalar_raw = read(BASE / "source-recovery-01/root-header-scan-01/core-boundary.txt")
er4_raw = read(BASE / "er4-source-closure-increment-01/explicit-core-frontier-203.txt")
require(identity(scalar_raw) == dict(bytes=4712, git="18d76779346c8c87399e25480d237d75d5deb0e6", sha256="06eb06716c661d8ec71cf5f42d52ec88b0f439da771af66fd53b3b12fd513abd"), "scalar frontier")
require(identity(er4_raw) == dict(bytes=4697, git="b1ba9826b1257b6a3102ff279f644ccd61bb9d4d", sha256="d98195b0fe2d23a5517ce594e3a0054c7c71d68c216bf412ce10e11fcaeadbd2"), "ER4 frontier")
scalar = set(scalar_raw.decode().splitlines())
er4 = set(er4_raw.decode().splitlines())
require(len(scalar) == 204 and len(er4) == 203 and scalar - er4 == {"Init.Data.Repr"} and not er4 - scalar, "frontier difference")
def reach(graph, seeds):
    done, todo = set(), list(seeds)
    while todo:
        name = todo.pop()
        if name in done:
            continue
        require(name in graph, "unknown seed")
        done.add(name)
        todo.extend(graph[name])
    return done
def sorted_bytes(names):
    return ("\n".join(sorted(names)) + "\n").encode()
all_results = {}
for tag, graph in [("source", source), ("ilean", ilean)]:
    a, b, init = reach(graph, scalar), reach(graph, er4), reach(graph, ["Init"])
    require(a == b, "frontier closure mismatch")
    sets = {
        "explicit-from-frontier-1505.txt": a,
        "from-Init-653.txt": init,
        "old-and-Init-502.txt": a & init,
        "additional-Init-151.txt": init - a,
        "frontier-with-Init-1656.txt": a | init,
    }
    for name, values in sets.items():
        require(sorted_bytes(values) == saved(name), "saved set mismatch " + tag + " " + name)
    all_results[tag] = {name: len(values) for name, values in sets.items()}
witness = [["Lake.Build.Trace", 4, "Lake.Util.String"], ["Lake.Util.String", 1, "Init.Data.ToString.Basic"], ["Init.Data.ToString.Basic", 1, "Init.Data.Repr"]]
for start, ordinal, target in witness:
    require(source[start][ordinal-1] == target and ilean[start][ordinal-1] == target, "witness edge")
final_set = reach(source, scalar | {"Init"})
receipt = {
    "decision": "PASS_ACTUAL_SAVED_METADATA_GRAPH_REUSE",
    "utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "manifest": identity(manifest_raw),
    "script": identity(read(Path(__file__))),
    "scalar_frontier": identity(scalar_raw),
    "ER4_frontier": identity(er4_raw),
    "bound_inputs": inputs,
    "vertices": len(source),
    "ordered_edges_compared": edge_count,
    "independent_column_traversals": all_results,
    "omitted_frontier_name": "Init.Data.Repr",
    "ordered_witness": witness,
    "namespace_counts": dict(sorted(collections.Counter(n.split(".")[0] for n in final_set).items())),
    "scope": "Root reread the saved 1656 source/ilean adjacency records, both frontier files and all five name lists. No core source payload or facet payload was reread here. Ordinary and meta implicit Init add one module-name seed. Source closure is not runtime first-hit, configuration/plugin or compiler execution closure.",
    "native_calls": 0,
    "shared_lock_calls": 0,
    "acceptance_added": 0,
}
encoded = (json.dumps(receipt, ensure_ascii=False, separators=(",", ":")) + "\n").encode()
path = OUT / "root-actual-graph-reuse.json"
fd = os.open(str(path), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
try:
    os.write(fd, encoded)
finally:
    os.close(fd)
require(read(path) == encoded, "receipt readback")
print(json.dumps({"result":receipt, "receipt":str(path), "identity":identity(encoded)}, ensure_ascii=False))
