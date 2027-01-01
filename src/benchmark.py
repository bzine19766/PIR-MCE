#!/usr/bin/env python3
# PIR vs ParMCE on a many-core CPU (Linux, WSL or Kaggle).  First: python3 benchmark.py --quick   Then: python3 benchmark.py
# Needs: sudo apt install g++ libtbb-dev python3-numpy python3-pandas python3-psutil
# options: --quick (short check)  --facebook (adds ego-Facebook, hours)  --orkut (adds com-Orkut)  --reps N  --workers 1,2,4,...
# ParMCE authors' own program: put their zip (dapurba-incremental-parallel-mce-....zip) in the same folder; it is found, built and run automatically
import argparse, base64, glob, json, multiprocessing as mp, os, shutil, subprocess, sys, tarfile, urllib.request, zipfile, zlib
import numpy as np, pandas as pd, psutil

QUICK = False                     # True: short check only
OUT = "/kaggle/working" if os.path.isdir("/kaggle/working") else os.path.abspath("bench_out")
EXE, GDIR = f"{OUT}/pir", "/tmp/pir_graphs"
CUTS = [16, 32, 64, 128]          # ParMCE sequential cut-offs on |P|; ParMCE/x=100 is the authors' rule |P|+|X|<=100; ParMCE alone = no cut-off
GRAIN = 32                        # PIR finishes |P| <= GRAIN by recursion, same value on every graph
TIMEOUT = 1800                    # seconds per run
SNAP = {  # name: (file, maximal cliques published: Das et al. 2020, Almasri et al. 2023, Pan et al. 2026)
    "as-skitter": ("as-skitter.txt.gz", 37322355), "wiki-Talk": ("wiki-Talk.txt.gz", 86333306),
    "ego-Facebook": ("facebook_combined.txt.gz", 869325383), "soc-Pokec": ("soc-pokec-relationships.txt.gz", 19376873),
    "com-Orkut": ("bigdata/communities/com-orkut.ungraph.txt.gz", 2270456447)}

def sh(*c):
    return subprocess.run(c, capture_output=True, text=True)

def build():
    open(f"{OUT}/pir.cpp", "wb").write(zlib.decompress(base64.b64decode(SOURCE)))
    cmd = ["g++", "-std=c++20", "-O3", "-march=native", "-w", "-DUSE_TBB", f"{OUT}/pir.cpp", "-o", EXE,
           f"-I{sys.prefix}/include", f"-L{sys.prefix}/lib", f"-Wl,-rpath,{sys.prefix}/lib", "-ltbb", "-lpthread"]
    r = sh(*cmd)
    for fix in (["apt-get", "update", "-q"], ["apt-get", "install", "-y", "-q", "g++", "libtbb-dev"],
                [sys.executable, "-m", "pip", "install", "-q", "tbb", "tbb-devel"]):
        if r.returncode == 0: break
        try: sh(*fix)
        except FileNotFoundError: pass
        r = sh(*cmd)
    if r.returncode: raise RuntimeError("BUILD FAILED. Run: sudo apt install g++ libtbb-dev   (on Kaggle: turn Internet ON)\n" + r.stderr[-2500:])

AUTHORS = {'tbb/atomic.h': '#pragma once\n#include <atomic>\nnamespace tbb { template<class T> struct atomic : std::atomic<T> { using std::atomic<T>::operator=; T fetch_and_increment(){return this->fetch_add(1);} }; }\n', 'tbb/task_scheduler_init.h': '#pragma once\n#include <tbb/global_control.h>\nnamespace tbb { struct task_scheduler_init { global_control g; task_scheduler_init(int n):g(global_control::max_allowed_parallelism,n){} }; }\n', 'tbb/parallel_do.h': '#pragma once\n', 'driver.cpp': '#include <string>\n#include <fstream>\n#include <iostream>\n#include "source/ParMCE.h"\nint main(int c,char**v){ undirectedgraph g; g.readInEdgeList(v[1]); ParMCE m(g); auto a=std::chrono::steady_clock::now(); m.runOnDegreeOrdering(atoi(v[2]),"/dev/null"); auto b=std::chrono::steady_clock::now();\n printf("{\\"t_enum\\":%.6f,\\"cliques\\":%ld}\\n",std::chrono::duration<double>(b-a).count(),m.numberOfCliques()); }\n'}  # old TBB names for oneTBB, and a main program

def build_authors():  # ParMCE of Das, Sanei-Mehri and Tirthapura, unmodified sources, degree order
    z = sorted(glob.glob("*incremental-parallel-mce*.zip") + glob.glob(f"{OUT}/*incremental-parallel-mce*.zip") + glob.glob("/kaggle/input/**/*incremental-parallel-mce*.zip", recursive=True))
    if not z: print("authors' ParMCE: zip not found, skipped", flush=True); return False
    d = f"{OUT}/authors"; os.makedirs(f"{d}/source", exist_ok=True); os.makedirs(f"{d}/tbb", exist_ok=True)
    with zipfile.ZipFile(z[0]) as f:
        for n in f.namelist():
            b = os.path.basename(n)
            if b in ("ParMCE.cpp", "ParMCE.h", "undirectedgraph.cpp", "undirectedgraph.h", "utils.h"): open(f"{d}/source/{b}", "wb").write(f.read(n))
    for k, t in AUTHORS.items(): open(f"{d}/{k}", "w").write(t)
    r = sh("g++", "-std=c++17", "-O3", "-march=native", "-w", "-include", "string", "-include", "fstream", f"-I{d}", f"{d}/source/ParMCE.cpp", f"{d}/source/undirectedgraph.cpp", f"{d}/driver.cpp",
           "-o", f"{d}/parmce", f"-I{sys.prefix}/include", f"-L{sys.prefix}/lib", f"-Wl,-rpath,{sys.prefix}/lib", "-ltbb", "-lpthread")
    print("authors' ParMCE:", "built" if r.returncode == 0 else "BUILD FAILED, skipped\n" + r.stderr[-1500:], flush=True)
    return r.returncode == 0

def authors_graph(g):  # plain edge list for the authors' program: our file without its first line
    e = f"{GDIR}/{g}.edges"
    if not os.path.isfile(e):
        with open(f"{GDIR}/{g}") as i, open(e, "w") as o: next(i); shutil.copyfileobj(i, o)
    return e

def isolated(g):  # vertices without an edge: an edge list cannot name them, so the authors' program never sees them
    with open(f"{GDIR}/{g}") as f:
        n = int(next(f).split()[0]); seen = set()
        for l in f: seen.update(l.split()[:2])
    return n - len(seen)

def save_graph(name, u, v):
    u, v = np.asarray(u, np.int64), np.asarray(v, np.int64)
    k = u != v; u, v = np.minimum(u, v)[k], np.maximum(u, v)[k]
    ids, inv = np.unique(np.concatenate([u, v]), return_inverse=True); inv = inv.ravel(); n = len(ids)
    key = np.unique(inv[:len(u)] * n + inv[len(u):])
    with open(f"{GDIR}/{name}", "w") as f:
        f.write(f"{n} {len(key)}\n")
        pd.DataFrame({"a": key // n, "b": key % n}).to_csv(f, sep=" ", header=False, index=False)

def generate_graph(name, n, p, seed):
    u, v = np.triu_indices(n, 1); k = np.random.default_rng(seed).random(len(u)) < p
    save_graph(name, u[k], v[k])

def keller4():
    d = (np.arange(256)[:, None] >> np.array([0, 2, 4, 6])) & 3; x = d[:, None, :] - d[None, :, :]
    u, v = np.where(((x != 0).sum(2) >= 2) & ((x % 4) == 2).any(2)); save_graph("Keller-4", u, v)

def load_snap(name):
    path = f"{GDIR}/{name}.gz"
    urllib.request.urlretrieve("https://snap.stanford.edu/data/" + SNAP[name][0], path)
    e = pd.read_csv(path, sep=r"\s+", comment="#", header=None, dtype=np.int64, usecols=[0, 1]).values
    save_graph(name, e[:, 0], e[:, 1]); os.remove(path)

def prepare(quick, skip):
    os.makedirs(GDIR, exist_ok=True); names = []
    jobs = [("Keller-4", keller4), ("G(300,0.5)", lambda: generate_graph("G(300,0.5)", 300, .5, 1))]
    if not quick:
        jobs += [(f"G({n},{p})", lambda n=n, p=p: generate_graph(f"G({n},{p})", n, p, 1)) for n, p in ((600, .5), (200, .7))]
        jobs += [(s, lambda s=s: load_snap(s)) for s in SNAP if s not in skip]
        for t in glob.glob("/kaggle/input/**/graphs.tar.xz", recursive=True)[:1]:
            tarfile.open(t).extractall("/tmp", filter="data") if sys.version_info >= (3, 12) else tarfile.open(t).extractall("/tmp")
        d = next((x for x in ["/tmp/graphs"] + glob.glob("/kaggle/input/**/graphs", recursive=True) if os.path.isdir(x)), None)
        for g in ("egoTwitter", "p_hat300-2", "hamming8-4", "youtube", "webGoogle") if d else ():
            if os.path.isfile(f"{d}/{g}"): jobs.append((g, lambda g=g: sh("cp", f"{d}/{g}", f"{GDIR}/{g}")))
    for name, f in jobs:
        try:
            if not os.path.isfile(f"{GDIR}/{name}"): f()
            names.append(name); print("graph ready:", name, flush=True)
        except Exception as e: print(f"SKIPPED {name}: {e}", flush=True)
    return names

def cpu_order():  # one thread per physical core first, fastest cores first; then the hyper-threads
    def rd(c, f, d):
        try: return open(f"/sys/devices/system/cpu/cpu{c}/{f}").read().strip()
        except OSError: return d
    cs, seen, key = sorted(os.sched_getaffinity(0)), {}, {}
    for c in cs:
        core = (rd(c, "topology/physical_package_id", "0"), rd(c, "topology/core_id", str(c)))
        seen[core] = seen.get(core, 0) + 1
        key[c] = (seen[core], -int(rd(c, "cpufreq/cpuinfo_max_freq", "0")) // 1000000, c)
    return sorted(cs, key=key.get)
ORDER = cpu_order()

def run_benchmark(graph, algorithm, workers):
    x = algorithm.split("/x="); algorithm = x[0]; a = algorithm.split("/c="); b = a[0].split("/grain="); a[0] = b[0]; kind = {"PIR": "pir", "ParMCE": "parmce", "RootsOnly": "root", "Sequential": "ttt"}.get(a[0])
    cmd = [EXE, f"{GDIR}/{graph}", kind, "--threads", str(workers)] + (["--cut", a[1]] if len(a) > 1 else []) + ["--leaf", b[1] if len(b) > 1 else str(GRAIN)] + (["--cutx", x[1]] if len(x) > 1 else [])
    if algorithm == "ParMCE-authors": cmd = [f"{OUT}/authors/parmce", authors_graph(graph), str(workers)]
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=TIMEOUT, preexec_fn=lambda: os.sched_setaffinity(0, ORDER[:workers]))
        if r.returncode == 0:
            r = json.loads(r.stdout)
            if algorithm == "ParMCE-authors":  # each isolated vertex is a maximal clique of size 1 that the edge list loses
                k = isolated(graph); r.update(cliques_program=r["cliques"], isolated=k, cliques=r["cliques"] + k)
            return r
        print(f"CRASH {graph} {algorithm} w={workers}: exit {r.returncode} {r.stderr[-200:]}", flush=True)
    except subprocess.TimeoutExpired: print(f"TIMEOUT {graph} {algorithm} w={workers}", flush=True)
    except Exception as e: print(f"ERROR {graph} {algorithm} w={workers}: {e}", flush=True)
    return None

def table(raw):
    d = pd.DataFrame(raw).groupby(["Graph", "Algorithm", "Workers"], sort=False).agg(
        Time_s=("t", "median"), Configs=("configs", "first"), PeakMem_MB=("mem", "max"), Cliques=("cliques", "first")).reset_index()
    d = d.sort_values(["Graph", "Algorithm", "Workers"], ignore_index=True)
    t1 = d[d.Workers == 1].set_index(["Graph", "Algorithm"]).Time_s.to_dict()
    seq = d[d.Algorithm == "Sequential"].set_index("Graph").Time_s.to_dict()
    d["Speedup"] = [t1.get((g, a), np.nan) / t for g, a, t in zip(d.Graph, d.Algorithm, d.Time_s)]
    d["Efficiency"] = d.Speedup / d.Workers
    d["Speedup_vs_Sequential"] = [seq.get(g, np.nan) / t for g, t in zip(d.Graph, d.Time_s)]
    return d[["Graph", "Algorithm", "Workers", "Time_s", "Configs", "Speedup", "Efficiency", "PeakMem_MB", "Speedup_vs_Sequential", "Cliques"]]

def main():
    p = argparse.ArgumentParser(); p.add_argument("--quick", action="store_true", default=QUICK); p.add_argument("--orkut", action="store_true"); p.add_argument("--facebook", action="store_true")
    p.add_argument("--reps", type=int, default=3); p.add_argument("--workers", default="1,2,4,8,16,24,32,48,64,96"); o = p.parse_known_args()[0]   # ignores the arguments of a notebook kernel
    os.makedirs(OUT, exist_ok=True); cores = len(os.sched_getaffinity(0))
    W = sorted({min(int(x), cores) for x in o.workers.split(",")} | {1, min(cores, psutil.cpu_count(logical=False) or 1)})
    print(f"logical CPUs {mp.cpu_count()}, usable {cores}, physical {psutil.cpu_count(logical=False)}, RAM {psutil.virtual_memory().total >> 30} GB, workers {W}", flush=True)
    open(f"{OUT}/cpu.txt", "w").write(sh("lscpu").stdout)
    if os.path.exists(f"{OUT}/raw.jsonl"): os.replace(f"{OUT}/raw.jsonl", f"{OUT}/raw_previous.jsonl")
    open(f"{OUT}/cpu.txt", "a").write(f"\nCPU order used for pinning: {ORDER}\n" + sh("free", "-h").stdout)
    build(); authors = build_authors(); graphs = prepare(o.quick, [x for x, on in (("com-Orkut", o.orkut), ("ego-Facebook", o.facebook)) if not on]); raw = []; ref = {}; bad = 0
    algos = ["PIR", "PIR/grain=0", "ParMCE", "ParMCE/x=100", "RootsOnly"] + [f"ParMCE/c={c}" for c in CUTS]
    for g in graphs:
        for rep in range(1 if o.quick else o.reps):
            jobs = [("Sequential", 1)] + [(a, w) for w in W for a in algos] + [("ParMCE-authors", w) for w in sorted({max(W), min(cores, psutil.cpu_count(logical=False) or 1)}) if authors]
            if g == "com-Orkut": jobs = [] if rep else [(a, w) for w in sorted({max(W), min(cores, psutil.cpu_count(logical=False) or 1)}) for a in ("PIR", "ParMCE/c=64")]  # 2.3 billion cliques: one run each
            np.random.default_rng(rep).shuffle(jobs)
            for a, w in jobs:
                w = int(w); r = run_benchmark(g, a, w)
                if r is None: continue
                sig = (r["cliques"], r["finger"], r["configs"]) if "finger" in r else (r["cliques"],)
                if a == "ParMCE-authors": r.update(graph=g, threads=w, configs=0, rss_mb=0)
                if (len(sig) == 1 and ref.get(g, sig)[0] != sig[0]) or (len(sig) == 3 and ref.setdefault(g, sig) != sig): bad += 1; print(f"MISMATCH {g} {a} w={w}: {sig} != {ref[g]}", flush=True)
                raw.append(dict(Graph=g, Algorithm=a, Workers=w, rep=rep, t=r["t_enum"], configs=r["configs"], mem=r["rss_mb"], cliques=r["cliques"]))
                with open(f"{OUT}/raw.jsonl", "a") as f: f.write(json.dumps(dict(r, algorithm=a, rep=rep, cores=cores)) + "\n")
            if raw: table(raw).to_csv(f"{OUT}/results.csv", index=False)
            print(f"done {g} rep {rep + 1}", flush=True)
        if g in ref and SNAP.get(g, (0, None))[1]: print(f"  {g}: {ref[g][0]:,} cliques; published {SNAP[g][1]:,}", flush=True)
    if not raw: raise RuntimeError("no successful runs")
    d = table(raw); pd.set_option("display.width", 200, "display.max_rows", None, "display.float_format", "{:.3f}".format)
    print(d.to_string(index=False)); w = max(W); s = []
    for g, x in d[d.Workers == w].groupby("Graph", sort=False):
        x = x.set_index("Algorithm").Time_s; tuned = x[[a for a in x.index if a.startswith("ParMCE/c=")]]
        if "PIR" in x: s.append(dict(Graph=g, PIR_s=x["PIR"], NoCutoff_over_PIR=x.get("ParMCE", np.nan) / x["PIR"], AuthorsRule_over_PIR=x.get("ParMCE/x=100", np.nan) / x["PIR"], AuthorsProgram_over_PIR=x.get("ParMCE-authors", np.nan) / x["PIR"], Tuned_over_PIR=tuned.min() / x["PIR"], Best_cut=tuned.idxmin() if len(tuned) else "", RootsOnly_over_PIR=x.get("RootsOnly", np.nan) / x["PIR"]))
    print(f"\n{w} workers (ratio > 1: PIR is faster)\n" + pd.DataFrame(s).to_string(index=False))
    print(f"\nmismatches: {bad}\nsend back: {OUT}/raw.jsonl  {OUT}/results.csv  {OUT}/cpu.txt")

SOURCE = "eNrdfW1z2ziy7vf8CsRbqyEtWpFsTyZjmp6KM8luap0Z31Fm4yqvj4uiKJnRq0nKVmJ7f/t5uhsAQUlOMrPnnA83VbFIEAQajUa/A3z2TJ2+/e1AzbObWZn2VVameVxmN6nK00E2TSfptFSDWa4m8TKbxGOVjLPrRarS6WLCNWfT1pNnz9Sv01SN0nyajpU3niWo2MvKIi1VsegN83h+Faj3s0lWxtJToAbZEt2VWbrTy9N45AeqSG/Q4lilyzRZlLO8OKCGlSrLEn9zFOYFASbtPHs9nxdlmk13TmaDwTjNd7plHhdXyitSADgtMzSFMaR5Ok1SX5qaZzn+YsDqNiuvVDxFZ/NxlmQlDXyiijJORqHa2SmvAFS/UPNAzaY7/XQST/uqn91kBQasZgOuXoTSqvzb2Rmn8UAlSmG82VR5/XQQL8al2tsNVVtF+vXeOFVxqWisn9BfOteg5bNZyaAFfInGboDLeQyMjNNxVkwAyPiT8qYzC4evNv47j3tjnpgLPeg4nyQp2o7zd69eE/A/x4XC1MTjlvLe/3r6Su22d9s+OlDlVaqKeGLm8kC9Pz62QKjxbDZXM0DujpteIYgLRThCJ+/fv1fey/GwpfYONrwLlJcVBkApY42BNB7i6TPVGxQKsIHUrrJxH9NHtWeYxECdvH3zK2q8oZ/5bDZWj/w7L+ZxkurxF9kEf/tZkeRpme6gX5A0CheCJULIXN1kebkAxdzOcgy9UPliOs2mQ6YYD+RPI9RwoiXMVDKb5f1sGoNQVRMNyItqns+StCjSIlCYqeIqzkHlk3Qyyz8RXY0yjGsk7SSjeYnB5GmBpUT3VymKZhmgi7lfwKDiARYkXuwt+kNMWTKbDrLhQhZeUb2dlU/+kk2T8aKfqsN4PJzloO/JkVuY5/GnWkGJdZS4JVix7m1ylc+ms1pJUWLI5VrRWqVx1lspyoFMt6hPi9QtmMTz2i2jrFayKNNlrdXZtJ8RHi5v4jwD0dfaY/5UHx96rPe5Dpase7fkJk0wxbW3PhXPgPbZIk/S1tXqk9s4K9dLi1kySlfK57PxeKVmNpzGK2WLKcitL2UDsBT1e/f1JValC3Sv92w4nvXi8SVwUuazlSbouVmHl+Dl6081NwcKLwUDl8U8TbJBlnDdFIgePCk/zVMCYAESeL5/WarF8/1QuaV7u1QKfvdkUdDimYKT8EoEo+uHT8BdyyxR/dmCmOB0duv5d1iSi3yqhNYODvqatA+l0pFnHoBTxv1Plwlky+jggN9tldkkvURHSXqZzmfJlef7rWS2mJaeHz6Y3rLpGGKMYFWTbOnR79K/Wzaj9vLHdO+HH37s/fjDYD/+Iel8//vJSbiMvOV/ecujo72272+3l73B9y/2f3je7yTpfvp978dand0fuM6P+/32/o+9Xmdvr9PppD2qo8el2+o4AN3MMhIlqYe5AiMRGmwU/t1gjqty4AFXaZ4HW/gzyw/UX4t/TbeCopVcoiqGGKbLrPS4ReIjO/afYjnrFPzZf4A0XySl+hu1d6eIIU2jdgie+Rn0oSZ0LcviUIqOwEMHtow4hIr7H8MnqlY0nxUBeObau+O1l8GY03ytXrpWL43zcUY1CcR+OkwBZgBF5YTel8uf0yGB+2CpjweFPuN+fQIG/h3gffP25PX2YB4NZvN06g0M0oOtvLflo5+B93Qw93n6tpJ4OoXMpppqqznwabyDIk1H3mAetIPu69f/uHz9y8++RVzxOQI3H4/xHIV5eptN+3ItMKieV3wO2tLPgJah1+idty+CToByVHwaFZ915/SUIBpgRRQpt/KEhBKNKIHU2Z5HvVY/LmMAv51G82bxOVQx1CqFpR6dNy48f+doPJsO79QtxGzqzQ/TRsPbnh9+1/7u/n57fvTdj9/5frM5Z2jmR1Hqa5re6YSK3lRLwqzzNl6K8DZdHEb0+jJabnfaTbTabO7gCY9a1kX4QPDKZAxDNWxNIwCGhStNT8ydnu55nPGcBzTvmHhQUdpvgQun+U3qTQT3s9wLQ/+OG1iYBgD84rDts5KpG79xnt1Uz6hmFN34xEOz6SKVkqMIsN3f3/Cvz7iH4gJRpDKeAIAxXxRXlz1ojt6dB/j8STb1FsGNH8hdvOS7B1qx0EZmeenhpV46RDU/wCXYK61ragpMGLMJng9ZtbGWW3/YmkS4JeryGAPDFpZIKy5IjngAt9lhaiLE0NQ3lgdp37/jWufL1iDLi7LZuWg2Q1NUpCRUpeyB36OVlWGes0O0F2bNJr2v1xWNzNzIWKWdDA34YXXdjPT1BWNg2AJzoLkjuHe30YK/ttYTT8Zixi93PPCdzqYhocnzxAwK4F9EZjRh9VAK9FOuyQBpmgQZrjBp4iiYkeSTZhVMro1h4PCgBjgaEWWjz/xDeCWhqsao0JI39YNeNrUIa+5ibgIiJXoC3oif0KL8Bii/OZyGN4RwvH1+c6GReAOE7ujLixAtnstjnjINQUELsz57kelX5pAelBG9nUkj2UVUhEUzKp15rwEBCAkIp8OQgD+X8ovoZgMsFQhV70eAZmfH133yz07nIlR01b4gwPv4U3uZ4J9WcN9E3DEAR1WiwX4g3Wr8aW47iiyWRocV7sKRaWcRCWWMLnilUxuLiyPdFNfoLyIpDeaLiAZKV7eCA1zeCiDzW2lg8TS6FTwtLqL5rUYPrm9DKrxF4SI0b0QLIFo3BGxJNzs74cMDIQ5ExW2vUiTUehgvnqHDmgDDO2nORFijPJa4DiUPAyrCguIyP3RJFljK+2ZlTpmlYFzccBRt8QtbvtSKuGFUSMdFqqAkzCBq5H1nzeaaWREbekKGWb25PE3RHgZIiiczxsdbIJHFphGtNtWzmqPMbFytivhCz3avKuuB82gIGF4HjDy9+d+D5OibIXkabZE8EeHOJSRchF2CepxJ2bgwuNI5Q4mFcRFlIg7Gjjww0mDYStdLnfXmrvpvXE7KM/3LeqJxC1/4SWA4kE59fgXk/tjyZjYh2psVLnxrxMvYlS9jV8CMtYSRnmxxWhM8rFgaXIrgQRXRIuvFrCrFut2gp1v6D/G0ie0IphYVynwN5nmMGxJVi1BIxUJ63rNPHh4BSGkalgFrKm5qLN1cBI89AaSWvpdM358c+iYAl7S86OKTUPLDihEizj/j9SPnSszOkwP8vS1Uu9Wa73QU3CLqNJCiOYqa06UuPVPrhsgJtSmGyE200wnm0O2n0D6DD44pAsvuiBqsS94M3E/YJJ5vK01zPheZgeElrSo39Sz62fYH8OfKapAm6N0P3fOL6K4T7AZ7wX7wPHgRdHaDzvNgbzd4vl+9QFVz2KL9D9wjBIOZpuXBh66Pib89jJa+VYdl4QNtcCCBB01UOZvBDsqHKXtfy6usUL0F/GEKuvh++8fn/lalTbfZumRUHVOdNL9TNY2ljpMyRoGuWNds/IOhN/QDVCD1MYCqdUcUxrKHexdCC3hCGif+nTppQRyH+Mn6leL5J6jOpzbmEbejFVoUTNnEOGnRDCVwr+Zaa3+Kuv7dSetD1NGWNq8EpahIo91DnebzPf/Z8/01polHzHAw0HPqsuKZSvemx2LoAS9so20rxzY3x+v7c6RbXNNGeLCfhS/IdY0xfIwIHLP6wUV5qB+PojYNFUCdV9QJWJp4dPTcv7iPOnA4HB56HxsYrcaWrfpRqmb1qhlXFV1DuWBeG5YJ9nV9aK4JzGsD5jKqGNH1hTVuezBcIsGdmb8eeWjj6adoEIN/heqJOGc3YWXpYGX5zVhhUkAH/h31ggWQhgKBZuUEU1NP24NGDJdtRp1GB2sp1CrRH4SVevjClNcoiCxj5hp1lsgsoQBXKNT/hFumi+aKO/ZoSTAG6n4gjmG6QtRmyN4POIYJC+IH0VcmdFBI6SAnD51c9/J4mlzhuoyLEVsQZuXHfeMr4a4bM/9Od9yMZi19GWoIuEguQwGFSuQq1CBRib4MDWwk7/V1MGvpKz+0ANM79iasYNfvyZ28Kdd+WA1KV5I7qSTXfsijpcb5QptQ7DLksefwLEKSErKvAvoLD4wdfdOOkFyLaMyOD94WEFHx+cgMxAwTD5hCED6aE0kfskw5UuIwPe5G7KcnYRZ8OFqvVndq8gKbzqbGl3jcPfxw1Ij9OwJ0hims0+wHptjZfRQTd9Ky4+kMY/5yN1SYwOxY6YSLH+kkacJemoszlnrzTXfJN/XGtvlqf5v6oZVKzevWs+3n+03uNb/8nOazet9Ynt/SOf5buag7DyoVovfHBg4H3srodYc8d2/e/mKYI7MMkFOGEGYHytICLnI8ftv9u/JOoUMJzXEIiiOonq+lf6Fenbz9f7+/BteiFwJ1qqArmBc4KIdIVLqEu5+Dl/Sw/xFOeXIBzDjQBiXtdF3TkWajnV3mZ2709gCa2hAUre5P1VT94n327yW0B5UO4cAplDiPp1CixosJwq1YtMD1bF5QNC+GXTqh4BkRvbjT/G+YGRm4QKhVkMCdp9Pa3Zm5RURie5myNjtdptZP00uLkrTJXsE6ZRKBxvGed2pF13gcAaOu0j/CVI8O0UoloIqICYbfDCBjvGUKMeWLolIc9eDZRw9FyN3xM3kSRfPE0C09E/GziaZ4Ofeis1NWKsTh2jPKxhrJ9/yw14h6IPaN0H1+BLLPj0L1FbD+Z6E6nCfQOgnzel1sBPWBinsM7E6n0XhKQeQ1VOoCPPtJSPmAn6mv8QDm+7ISv0hrWibs7UImBCIZu5u5lIspi6grkRqiPKyjC0yj+AwJo7H28NBtaVl0hWgA+ZLrSkbMEWhJY/B+C06Ds+CYkyoQGkX6ADk21B/RMt6ioTttxsxKVm0kmn05L/NDxsiROqlbX+j0NDiuyvZ2jxSWCqsqV6RRCLLMVZ5OxNVnVMhPZVp4ddus87z5Yts71Trl9p7f3MdaNirmBmWL0hEowYNTOcB/kEQwTf+M3kXtcibHATFTN+4uySP3p/eH0cnrl2+Iowq5INTf+6RAWkj/0PkqqO1xQgUxdEkKsGkk4IlZHyzdMRmpPahg3bfv5OpRDYCJFJkxKxTKtIl5kF/LAZ0JaYATbqTcTV0xJbwTHN7VpnW85ImTGm9I4bozfQsNUOvLdrDs6Ok3ky+BHwfq7ROEY8ZjUNUmCpvdVq507obAWqcwHsR2t2qJGTgQXOaGkRAU47gokxlYCJMdJvjVya9dpMTk6tfT17+sz/MVYmvqbGdMGR+YZXDvJRwYy46/oiUiiwhy1vuiLNII4Z9ObQpYIrHVQZPeaFg5JPQFO2e8NAYpaN9Yz4Rd547CIrjXps+SXH2gD2po+yTgWRkvA+IdwXbXug6McdPdOTL6Owwei6YX1mtLWqYAJWbXsh1FS7BeU36GB9RKjUetwlPv0/TSjEi99j9se3bgTX2FVpvesrODt40DmT1orAi4Q0NH2oPDNLez1FFUBPSE94Mx8xK1L1lM1GE03gTHaRRHJxiXt9AQMBWqgRDUbD3Soln+oHVMAQ7i+Y1/s8INxVsKta+CjFeYUpv7F5OzdRqdhoPW2SmEP36B9GWbfjvAPX6voiv8BUOl4G5ROoHIQeVv50Ugk4YqwjiPMFOVoeTeRLaODLA0A+Ro2zXyMHxMmJ6e69axoLnUDWqjyr2JSraJjS0J9pWXv81W1LgxeZKixphHYR09FWbGsMTXnDhUyLjGsgSmx3D3ZKHSXOjuITi7e1h/Rax2zAocAKv+ELOMSXa2A2o+IAk9biGU29He+GoQJCD1IOiyUWIM4FZR2YJUPIlw2ULGluevjgkViGNZMnqEeohwUJV1BqIAuT3T98dyK9SkmDIMYVjhSPSBlCOhEMzqBhrhIYENdt+/Pj2AX3CUsvwEsCw0OMwN44DKZDYVpXTqEijzrG6s8ELKafQ0S+NBNgZEVNylDjfdRGwdEAkNDAlRIN5ZCzQkaECAdza/1O9atrTi9Ftbqje+oYMEbPhML9X5o2s1YewKzhu8VpMzKTmrimbz+4gr6l6Fn0cEKDgO/RpRh+urJut2O0dQ7jgwqTUfmotmR7CA8CGIUN5B6p2hxRumRb3+jxE2/C8EHLGICDzn5ozu7vmO62IWaVJ4FROBfioU1MkMKaSzOTK0wG0/Z2PkICIrF0SoMJtwLU8WFD9c5DeUV9tLx7NbboQTL78r7DCTtkNWjEIqHREzGh1i2GwLMT4cA4dnYukDygaAFAY0g9e2mq080nVCQsH1Ixb19X2U0yQI7plrXlc5Gg/EJSqaXrJOKOE1LZOJAoKEZaWMINDC6aHSPOeU4TYdGt1Tl5YaImZ9gzrrY7rVOqpkEWACfn77z7c/vz5QQ0JnfBt/YmwugP9cXcXjweNrCYrPGNiHfeKkCevFxaoMlfZTz3IaA+KMGTQHq1lHd5yrgsSKn1sPtbV0C4qimwWYNBp9rME+/ODULEYqrH1WHkW7eEYeV8mUYesLde/v8fBw1zgilChaKwv/vH8h8CUu6gIkGKfzKHm2a1bqcQcs+3iXRGS4Ym5T1credpjH8a4fHu+e0zLCwqitn+OOFN/Xi4U0yhbbNKA+hC7AYw3T+QB3IBZW7fbYudvMPYRJG/bxb/QMOtWs2rCQe1PKjBswM98mSbBBsROWUrvvECjMWELi5MxHiAscR8cdGwZiB3glpfqLydzTijLRDXJVFkQ6dZK+c7U7mhon/4neAnWv40vDjCHbCDld68QkxqGtcubWOXMqHVd1jp0qx1WN/wg7GKzDGCbwT3kleRkeavL44Qnskb/0ea8D1m/39OX7V3/3boM3CKHCzENSKUJ3CWIGcMq9oaxLWQJcsouS3VrJHkr2aiX7KNmvlTxHyfNayQuUvKiVdKjpTr3tDr3Yqb+5R/X2bD2944A62F/NOEWSyA08AY7qZbJIJKRnHRiq23JMAY5Q64hQFDkBId/6I0jSWQ1pxRqvdm3YrRh/Lgbyf2cHk+ayioI16ydtAZzyk+fXLaAVH03N4FmxXFYNl0o+fcFysYZL9zFLpcWGiuGpmznWqmFSs6aTZS3JIfRcfuv7kAKhf+fqLxvVF+UoLjWB31rXzr5JOWNw80o1O6sKVhWzZFktb6OrLA/g+GWtpLVRKfmKAqLf+oIWgk5XtBCRNKWebK2GwAJvWq8fFMOA1EGaTeUod45qx6bTV0h/zZo6qWi5bg1tDmFuNobqHhbvhC0wzvKqeC/RrOREUTw+tIMlAwrLSwZKrIFGaNkRA0ebW7BRaCX94E6edUOdnYCM6KEf8qjga7REecCJTnAJtyQpAQkJfmjTAlxOh1xN6ruaKMvr34CxG+wd3hLUXfLqWBFAYeM3/pO/IJcAuxvePFEPWsp2qZH6Vow6z9P7rJ7ZvVDYbhWobjxNs5136VWeYSscdhtdxXP4mTbtulI1vqf3V2CbxsHB4/s0DhlzR+p9t5aC8ur393An4u8ZrS+GE3vrVHJggMM0FKraMYcdZrTTSpybifLaB+ql2U2k9hT2jfEmBeTchtLUktoyrzTvz+Q1GhBUjCts4vuOtkTBjzo5gAbYabf9L5IztqmsM/NvCPF8ibG/7zbKQti6LIuoLFqcpqSzSTzgp+Z1w71/f0/FZ055zSlF6WiWY/MbZ5AN7gog3r7GrP9/kC1GMa9vxViW4deiRFrc2AgI3nGY5oYYiF9FP9AjVTc2KC32kW9Q0G3pKP6IZBevFHe/k9cORjarLfNNIhnaY14uPHKep66/6COG8PEwCz9iCHh0TpU/XtT4pBSJuGPzjwo6rRblM6/4JSrB93XB+UXJSDLqGpi91pLxmiTjNTBLMF6TQLxmCYlyEA1+7uWBL0+0qLw2onJF8P9pcUlGKCgvLGvismRxWf4BcSnL/xskJhY0KN8PvyIdpb0NAlLzhP9T8egObl1C0ojWRaTIkg0KOyZBCL2+8U8NE29D8cEB/LGX4mJAeKXaVBzQ7qP3XVUWnO4DItaSt+BkTHJciKBRHotaitdjR98thAYiWbTq/JYg1aZ8FqB78mzmswntY8XGbN0CdjTBtYhQSiA99dIkXsCIiU0XEIlYHDF5qCQ0BsEie4sRx/skXlfkM8wgXfJWFX06fX8nG2Y4bqThP1K9Sq+tnkpU6YhhOUEo6qti9fQ9WAOw8whfoSzJdc5i8rC1+TSuzKcq33FNTamE0koUYA18CrveYdiNMpqviLKncLT6+I+Mp1F6KW9alJAupSvx+I2cQXphJPaxLhd/KxnVcu/4YB84Ffmk1r5ARRCg550jo5Ntn/D6rClc1YIknQuBGJA9D7LSu3aOVhQv4gvVMA1Idcv+ROJDxBGMCunuEUIv3RalsS2rpNkuAydbW+sKHHaGl5kQAhynFEz+j3P2TuHDu1O8hRl/2SZa2buskhvap0H4ZGeNuhZhkfXHlLg3vYXXW7sCsSpMUBOhfWwZLuAreOEr2dEt8vhqMR3mn+7aIHG3eHotRRteo7aPOEXnjht/0LsmGX6asW6e3D3e4RTSj9um3YeY5/55Z3f/ItyU61bbY4VVkHo6xEwq3buAcAU9z3F7sj4nO+DlEr4PclRodW77XatLsy+KxdN3LTh4LGkruqWIhA2ISZuNxmlLkNTizaCy4fySt15c5uk4xvEU/tFpa3r9hedo3vjI0PC7lvbSllqVAygIA93f849Eg55G71qUN837CxJZRhL1NstomyqEit8hHyxuo8SEkshneBLxM1J7quxI6JJ3tDf6criI877eLK/GyJyYQGc7bV1v8oXx6AYpvFyXtDhoT7E6bSU3LfDYbIDBTlPp1AYskYgBAvkSRoxeat6QaWs0rNq7Q7N3FEm5fyctSvKuVTsflE1ofzn9pKkDOa+GTjpHatIJzR1E8GTX3u3hbs/eIStlsm/vnuPuub17gbsX9q5DzXSqdjpUuVPVJkk/2aueU8LLBDvgSTKsELhDzjxvRAyiDSIokXsfoqhj0pUwDL0PqF5h11bY3Vxhz1bY21xh31bY31zhua3wfHOFF7bCi80VOhWUnUfA7FS9dB7pZq9qZU+3YgHb1wnVa3rR2982KUU1plGlgASuF3wbFk9pEkUCm21KHA58tuI0uKm9RmGAPo4IcV/d5oNPTtJB1aAcXLBNbPu9KWTjk9iaOoWjpwVejl3VmqWq33DZIu4ZWThCidtD47YyrDxguGm9uEu5lEXM23U1tNoR0O1682pfrTuSIzo0xH2oz1pgUePN9R4HZlCUUhZZ/aZveC7JTmddqpd2O4k4bJTx2Ej+GPTpIE91RrluGXNIwHDjPMB3zKq7UaNLLE8yd/ivDpDS9gLLQ0IjN6BIm9nmSftJfp7Nm52DtilrH7DACCsG1miY2fTBtClOgvvzrE+R2odqh0cYCh+Xl3T0S+8RYOoagma0JHbkwFeExlHb/wKrZrlBk2wlWCnKGZVBqabTLTRDh1amC5gIsHuU4GFO6m5lQCEIsKaG3QnKo5ckV0gTs4rhCcWzTjbJJRjj2t0m4aBgm2qD7qpZq/IiStKzZIq9dybsZvJ3biN2n1AgydjztchLXffTlrQOSZmWoLHpQ4dgpiTIuJvQ4VVI/yTMFmJKFPC1TUeU5NzBn1sgu2BXG3Q+5cXjW4qRd6A1pFPn7B1YOH6Fuzw7ivJUK/ZZJAv1C3MrK5f2yut3ksgzpHZ/r2XeTx0yx7xOQAcFINGf9lrtZP4zXG/PffbRmJ4q4ZwQRrOIXsnI7GBFVm6biRQ8qAcX8kMLuLFIctizf8woqflOVc3f+nWKemQ5izZEZzeUUqvKCTp5jGwed8s+SiH6mJmyHfFpMaGxo4hAvrroquZOW8QWSb8y+qL228mDKCJ+TmyZ1XJefK4KBWORl6e8iiWqQ+gaSK5KJi/bk+PAHHczwTlRmRxXUHjft3nTsUmJla7u712A7++FR9GWTKMHSz3Sc68rj+JTzcu+tWPfYACgK2cYLCyIYzYFvTtlW2NFgKuxTJNk2KUXoq7msVr66COXsDJdByLyxA/1DqurFqtXOOWHRR7JpCCjYeLCq51vUR6UV2ArH2fkfQmNw3fFFux2HVuQFoqRBHdOJRS6spc2akqtnaOa8HX7Bp4fq8YZE1ZX8B21gRawy1V8vbaJjZAK4d9pVUKcbZqolwdU6MujZoTTVGpWbd2cteeqEZ7Lqx3ZmUHHpxXITebjmaCKIU+czvrz1TcatJjXt9PBjF2Bc9yQeJddEz04qdO+lotfMf8YtscDWKLD4UA41suSeB6YfhvzEWXBCDCvnNzjFc9cKMnHNvdYm9iv2L5+pcCOciRZwvmXU5blo07AvPVIymDeqnLWHCcgFxs3IN84jkAcwBUZzx9ukLDQCV2lLvcda9ZRBIgork0G53zUIrT7+je6dn3jthZQhiMpRi0zKXUz65WSHB8gGN5kUTMcJaOuYrDnp6plfETXNe9QLbqxmjuctEyMI2ltinIkrVqcA2ePBUmLYx2r3H01LOFEPtBJQA0F3IeOf/C1joB8U3Q8aTkBi9r2z0ci4l/z61fxcCcqYMMCr1S/cvZvjKL0JclIw5Vz4Luvc4wSnaaY23C41NZHuYhDn1Dgf9mj//mRzj+7AXDdNEvMz65Lv99az8TDuXWAru7AB9ig+EQSIdfcEn2an8RJdUzcTEfjGagbg6+JiayYg19mHP/HYWbL5XSgOSDACCjA8sWYMx+9ZVevSb9zAtF1Tv8Hz7j8+v6Xf+o3KOtWjnKobZA4UC9w9iUS93XsFweBoO0+HYlmTqjU+Y28QFWBI9P8lt1hZDaWGLj+bUrgMXmw0MpMLgqwCjrgQpfyVlz26zmFa5mS7sP1vSVcwg08PLr5pfvuwMJZuXXUu9CFi/Y+5ujUaGg1FySItgLW1tQ5mv2Iq2rWbV2VTLR4ZDKeebnpTUGNhvPKUd8GqLlU+HCLgti6um+6SmtdiXRxW8IBb3cWAGxjdXp/sOpFQlbAej7qKgIcTyheeBTz9rUvO0u/5is1rlLXU2ohFl+p60SSfd2LaTebfNWHJJuGSquP4L6BpNd4zFcEERSoqb5Z0hJnX0/dG8IbT8nB0+bMWriQcGHeleuluJ82hawM+cFv88712vCOu2Q8Eo+NKSXv+xEH0erl7KOnYti37IcxeSV8sh5tN+car0NK8KB8j0+XfFzq4WvjBXt9FOCYJDqFAZcIil2vik/RlObC0r27dpA9uIrM3NVkeErPcZwfDsW6bsFSIMVlzroEXRnN4R1JnAb9pbBSIe/qxcGFmlwFrZyyzJtW4AVpJvbACcfn/1SjwAGFHTeZ9uBzo5p2M3Hjs8NdOhOqXXO8S76AaVmrQubW0Y7UBpMZKfNuKK37DiKCjOflzpE2n/mq8qwAqvAd8g5ED1u6RrLxrmR/wLNCKWrNCCQu6OeZQwnR/McHx/ev3Mc8sxUFy+kKeimU5QZ9jZRALADHL2JcElTMTglGxiOOJ8fxwEFFoYAXTQoWzpv4A717mzeRUfRQnxCDRxuFNM2l9T6gFYtA1m///BQRDzpxZov7JHDBS7nUslOCYMP0fTkEqij2Y6m8mgw4f740G81kw3TUUKAspVapOHri69qFbC3GhlW7p5hViz8fGXXyNBalZw7CNRldKN+eB1p4gWyKVjynfRqe55xy6s8DdnzVWkOW8WprZt8E6cJX/fN9HOFEerGvXZn62qwac19tGaG08oeQwQyu+gGlYctNA4nnwQtzR01ok+PFdtVe9fjsK8+Pv/y4smj2tx3w1k4XThMXSY15sDb+EO7LZP7Jw2DmMpwmYjWmlEc153E1sUJ0/j9ebF9Ihj0u9+jS7pVAAR3i5G6fsEXHayWVzYyiXRTpfh38ofdtXZ9gkOuq3tm3Vjz+xnoVaudArgYLFfX1mq4tPGqHslEoKUY+WsA6Me2eS//oUT/U+kt5lXYapxkludDRabxPC1q0eLtnVMbbke03CPTOfzpY/yYeLyCgkT4j32yAD3xCmvs1tb5ydDydCxJPi1syBLzqhKJAGReWNB9IdAzOU3OyfV/Owm+p97RTrDoFX/qYTCh9h/M/uXGdI0CZpQSpDFD2VWuocfBZQUPOimKBxuMhds9bG+GE6utjCNoURuo4SpLkSWgsVPod62+3opkM+o+xE2d9wEdfYylaOSaeY8+pKojzUGvBNHjX/dvlL7923/7tl5diEI4O6TQqvmg3GtBpp7Moev32l/e/VQZybY/UQ0K5itOdqLLmJGxTG0PeN2NYh97A/TjEfH60QPy/CSQh5l0xrGO7OtScRPU0Kow6otvB7KBuYwoO02jITWGWX42fCx7S5MbpYqVxtsjzvm3Qrw3CPTnTHPcndQs6WbvWmT6FG+KDyc64JOmadijrxwU7E6/A/7QMGbfydmCuOuaKyVIP20qOgPb0OC5jXc1niRWUFsSiQjJ3TxzdhUmjYILMLX48tjBZvh5MDEKpT4IxuiL2TTDiqkNXAqPhxMzxaieImyaaiO5vgJrEzNyBerwihmSBn4JvbLCzMAWcRQp98JHY8UqEGR+I4BPA16xJWEGoltpT1Ces+MuKMKSD3iakzWt0RRafEzdjTJ5i41hIfwhlhDd906GbjhvDHs5q4euN6UfWomYL3jhHj6JresSRZ2pc8Gkdsw86Bu1s5JR4NO1gdwnLSas5vBZHoUj6SNdjVx0DiO2XhKVzkeXagZdodyw9MX4AaNF3UmB20Tzog+O/LSqMJVXrKZqGkrVU7/+r4UOtW69ElYczNzAo9s43mjsPm3Eoh6KZSXC04AqFzqGPoRDGoZBEHf/yqNqnKhaOlF6E/7EX8Us4ciOqKwHVOsa+GEh9MEsIYRHiWHkAlwdhCcoGnxnSjCxzpL2kQkRGAmCN5b6N+KlL/k5F2w83eGx/zopyo++FWQJf05dy2HvbEH2KL/mEIL7KU9EXpAaUnGQwNG4YCm1xGwnClSN2yEjUhyE/4tBXuPF0+0i/Ybgqs81MeOaED2+fBgi3c6WQmnHJRWexa83lw+hO2Bxty55nfdplntHR5tZvqCNkpi+d24nc6Sp2ZjSdDyM4b9j5Y3mVYCVijEQGG5HGRKSxoHNuePly2jYzrA+jxkifXXZDqi0fDcIfqCFnkPfyzeXvv7w9C7q/vvrHZff9b69fvsNxGMWNL18/qGrSCbQysgQfzMhHJoskoRMS6asUaL594Qi85cEthSBw9j7vJpdKdAd3SSUrhugL8im4JoTahkhvH6FqxI3ikrCZ4NdB5YPZusi9jdAbD9obaZ8Bh+j1dnmir7SvEWSTfWov8yYTbh+OI55ty9ZHrbFY8FxsI2ZCEk7QzIikat3gTfBMmjWc/6VZUPNFKNMJb5IekOzlNkuLBh5MBL0C+CGvj4ZeHH/9gRIC76jMY8zgBKm//ePtCZa/VOcEMeEBK6ey1kaM4vtIIAjN4aqNRm3oen2720foQ0aYUTVf+TxLttzsIqTDj8kDQd0gOjlwP6DBDzDY019PTnCYYRuujWxZd008KOrQw3vGYBsYM52+DbF6pK3s5LF1eEcPhVUGcKKBZ1KkBKokrYkInS9RehFWbJCVS61E8CzkpEbA1Kmslz5Oa0x3eAHa01NSx8EmJDxiMmcKBkMgnwumSU9Wmzy1FTsR4mHyImohvUCWN2bRErQjJUxHmqryiqo0u1hau36JYLTGmubrcEHZdAhaH+TQ1HpQpSWhyUWPvoRjXwIt1paeslA8e1aZkNV34epWJVQnRdNJGwqLlPZUlBpvRahrUF5XMed9IcWMs01s3Io+hAZET6qkMsQwWSiDTxvmHYcxMW8qp6sOXXVWeXbs6xip1mxnWhNz2ljVCmzy9Mb5in2d7MFPtUalmbFvmLLzzDhYa6vwzqWYDZTy4DqgI5q0+qaGJ7TgJjGlhtFnCvJhErBCv43LGxaHpEsLjWtrCgetWf15ADU2oG/IRVv4Ct3WalYOtSeqpq4fR9SuCQoD1wP6rtHWzs4WgI0iGJs4jJ9f8+9m57EhpV3/Ql5sNilUbb6GQL1bZkM3USw5wQxRzOQu2jdSdEmaORbLKODv+/TtkfUz/T2wkf8T/BBjb4bDaeyHtA76JGH1IORzEKa++QLDT7NzfXlxoL9/IdJjHlGYaUt/JnIrEL5Dx7lyueyq3OIADB/kx6Wc/0aFyEjlAvpg5FZA5zcw5miA0RaitluIUOsTAOlPqM8CfFjPadMfUIo4d4iwhTJTqWMq6a+GDAP5REhVY9fUsFqFMYGX+Jam3srRWwzOv++QmqBfkx0p+uMgGmhs6tnyu5He1E1mnJlPXYEo6f5e3xBboDFGOpN7CJ+bUy+oYyswqdUgfnttfhucCAXAp/rraQA3ALjBVvCvLXr2r62Dv7b2gWapyCPD5oPB+i5utQYzfzgTgNIuaoYJLj6eVN5QbUqWXCSDke16Q9pWZzcXrbXL6QAVNpAMgD5MfoKaj6QtyWoYBk4tQQwSB7aC79v8z6cUgnDj4CkriAY/XuBGZxDQfX8r0DlD8lENJ7+ghp01sIUwOb4GO28yCiZ5qMOoNIEMm4TOaD3IPeJIW8EuA9oN7GuPQMzhDQuyiWHYgnQw4Mn8HpOpm9L5cD5un3nzbXM7GflfGQt9w1MPJg568JH1g1TQzqaJHc/1Ip6WiwkGZPDNxaRUMWnal/XUkGWwFXB270ngETfC5zym9AkC/5FBi9Szg2QZbu+M4HeQwiJE7rd09+lXBksfGsVga15TyGM+iXdMSYjtsLYUSfcMWKw7S4/HJwnMDjYojz5oUCNW1y1MZMQ1HcU9tWtdZnhBHGV4f81J9qLmI6NUTOsfk+/z6c/zgTkTy9u6qD7Td0uf6RvcIn4No8E6wALTR4Az78wX8x6ZD5b3hN/PhG9C3aWdEy5ineaSpK5eTdUQqn4EI1+cFflyK+bla2PiTw/qDwvWviuoFVz7VUFSFOWbgtVkePxBwep7goV8TxCfE0R2xWex6IQ+HMRocdC2amO3XflnzaS2q1mtnI6mVtPWotlc8dd7V2zNOYL7Olp/EeqrQwUIe5O78ZqI4DFibWRlcMUWp2i0BKJFPI+UUL/lCMA9IwDzRQF2i5+Q9Aq58377vfvyb68vu69P3oDQdZp4bba2nlFU5FmRjgfPyMexAI/egt4gDno1Pt/9/jkcraSUjHraST9ABwUyrvEIk0CmSEF5UQMUbf1z8vcP7/DJzzHIqjHq+bxRbNHKF5dY+HlRRGilmqYH8Tbwl1YnEStOWrfia1LDLinofDkbeN89+w5uXNZSNNFv3f1rizdsg4z/tYWvjBL1E4Lce9YY3AKt8TDp43ZqLiZ2fbCaZIvjJX+4w7nHc3Onv6NguZt8TUG6a3eej5cCwyQdxpUkuxkSibAk2BtQI+J/sxWsZmxL+HAIl4XKUaduiZzIV71xSQqVVh343iDCFtCe8eoec3M56fF9Z/DX4oE+2Tqd2DVMaLU33JS9m/Mecnx0ynySLXC+emW/rtg1n9nAlWAJF+ZzGfbhT0YAds3nNZ7ZZwftVjuw3srAsSACfXyGtKg/pNGtvpERlB1k9wfl7k6JYwr2dsrdwKXJZ5327j7aZmZXfaVW4aPslKGAr9mKq9D1B/43+WDu7g=="

if __name__ == "__main__":
    main()
