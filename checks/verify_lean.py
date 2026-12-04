"""Compile the indicated Lean import closure and check declared axioms and kernel replays."""
import argparse
import concurrent.futures as futures
import hashlib
import os
import re
import shutil
import subprocess
from pathlib import Path

MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
REPORT = re.compile(r"^'([\w.]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",re.M)
FORBIDDEN = re.compile(r"\b(?:sorry|sorryAx|admit|native_decide|axiom|unsafe|ofReduceBool|ofReduceNat|implemented_by)\b|debug\.skipKernelTC")
AXIOMS = {"propext","Classical.choice","Quot.sound"}
IMPORT = re.compile(r"^(?:public\s+)?import\s+([\w.]+)",re.M)
LOCAL = Path(__file__).resolve().parents[1]/"lean"
WAGNER = "LeanPool.K5MinorFreeChoosability.Frontier.WagnerCorollaries"

def invoke(argv, cwd, env=None):
    res=subprocess.run(argv,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if res.returncode:
        raise RuntimeError(f"{' '.join(map(str, argv))} exited {res.returncode}\n{res.stdout}")
    return res.stdout.strip()

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for key in ("mathlib","wagner_source","fourcolor_objects","build"):
        ap.add_argument(key,type=Path)
    ap.add_argument("--target",action="append",help="restrict the closure to named development targets")
    ap.add_argument("--reuse",action="store_true",help="reuse unchanged objects carrying a matching build stamp")
    ap.add_argument("--jobs",type=int,default=3)
    ap.add_argument("--replay-batch",type=int,default=2,help="modules to replay per process (use one on memory-constrained systems)")
    ap.add_argument("--no-replay",action="store_true",help="compilation only during development")
    args=ap.parse_args()
    if args.replay_batch<1:ap.error("--replay-batch must be positive")
    lib,up,four,build=[v.resolve() for v in (args.mathlib,args.wagner_source,args.fourcolor_objects,args.build)]
    build.mkdir(exist_ok=True,parents=True)
    if invoke(["git","rev-parse","HEAD"],lib)!=MATHLIB:raise ValueError("Unexpected mathlib revision")
    lake=shutil.which("lake")
    if not lake:raise ValueError("Put lake on PATH")
    prefix=[lake,"-d",str(lib),"env"]
    binpath=Path(invoke(prefix+["lean","--print-prefix"],lib))/"bin"
    version=invoke([binpath/"lean","--version"],lib)
    if "version 4.35.0," not in version:raise ValueError(version)
    paths=invoke(prefix+["printenv","LEAN_PATH"],lib)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(build),str(four),paths]),PATH=str(binpath)+os.pathsep+os.environ["PATH"])
    print(version,flush=True)
    print("mathlib",MATHLIB,flush=True)
    modules={}
    def discover(name):
        if name in modules:return
        rel=Path(*name.split(".")).with_suffix(".lean")
        root=up if name.startswith("LeanPool.") else LOCAL
        content=(root/rel).read_text()
        if root==LOCAL and FORBIDDEN.search(content):
            raise ValueError("Prohibited command in "+name)
        deps=set()
        for dep in IMPORT.findall(content):
            depfile=Path(*dep.split(".")).with_suffix(".lean")
            if (LOCAL/depfile).is_file() or dep.startswith("LeanPool."):
                deps.add(dep)
                discover(dep)
        modules[name]=(root,rel,content,deps)
    for target in args.target or ["K5Total"]:discover(target)
    def compile_module(name):
        root,rel,content,deps=modules[name]
        obj=build/rel.with_suffix(".olean")
        stamp=obj.with_suffix(".sha256")
        h=hashlib.sha256((version+MATHLIB+content).encode())
        for dep in sorted(deps):
            h.update((build/Path(*dep.split(".")).with_suffix(".sha256")).read_bytes())
        digest=h.hexdigest()
        if args.reuse and obj.exists() and stamp.exists() and stamp.read_text()==digest:return
        obj.parent.mkdir(parents=True,exist_ok=True)
        report=invoke([binpath/"lean","-o",obj,rel],root,env)
        expected=re.findall(r"^#print axioms ([\w.]+)$",content,re.M)
        audited=[]
        for theorem,ax in REPORT.findall(report):
            if set(filter(None,map(str.strip,ax.split(","))))-AXIOMS:raise ValueError(theorem+" "+ax)
            audited.append(theorem)
        if root==LOCAL and (audited!=expected or REPORT.sub("",report).strip()):
            raise ValueError(f"Unexpected diagnostics or export list in {name}: {report}")
        stamp.write_text(digest)
        print("Checked",name,flush=True)
        if report and root==LOCAL: print(report,flush=True)
    done=set()
    with futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        pending={}
        while len(done)<len(modules):
            for n,(_,_,_,deps) in modules.items():
                if n not in pending and n not in done and deps<=done: pending[n]=pool.submit(compile_module,n)
            if not pending:raise ValueError("Import cycle")
            ready,_=futures.wait(pending.values(),return_when=futures.FIRST_COMPLETED)
            for n in list(pending):
                if pending[n] in ready:
                    pending.pop(n).result()
                    done.add(n)
    print("Compiled closure:",len(done),"modules.",flush=True)
    if not args.no_replay:
        order=sorted(done)
        for i in range(0,len(order),args.replay_batch):
            batch=order[i:i+args.replay_batch]
            replay=invoke([binpath/"leanchecker","--verbose",*batch],LOCAL,env)
            actual=re.findall(r"^replaying ([\w.]+)$",replay,re.M)
            if set(actual)!=set(batch) or len(actual)!=len(batch):raise ValueError(replay)
            print("Kernel replay passed:",", ".join(batch),flush=True)
        print("Kernel replay passed for all",len(done),"modules.",flush=True)

if __name__=="__main__":main()
