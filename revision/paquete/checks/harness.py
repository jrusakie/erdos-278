"""Fresh directories, pinned checkout identities and checked process status."""
from pathlib import Path
import ctypes, json, os, platform, shutil, subprocess as sp, sys, time
from ledger import check, same, sha

TOOL = "5045d0056413266e57c625dcd7c365b10e377c52"
ALT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
ENV = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1",
           PYTHONDONTWRITEBYTECODE="1", GIT_TERMINAL_PROMPT="0", GIT_OPTIONAL_LOCKS="0")
for name in "LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LEAN_TOOLCHAIN ELAN_TOOLCHAIN LAKE_PACKAGES_DIR LAKE_CACHE_DIR PYTHONPATH".split():
    ENV.pop(name,None)

def report(path,data):
    with path.open('x',encoding='utf-8') as f:
        json.dump(data,f,indent=2,sort_keys=True,ensure_ascii=False)
        f.write('\n')

def simple(argv, cwd):
    proc = sp.run(argv,cwd=cwd,env=ENV,stdout=sp.PIPE,stderr=sp.PIPE,text=True)
    check(proc.returncode==0, f"{argv[0]} returned {proc.returncode} in {cwd.name}: {proc.stderr[-500:]}")
    return proc.stdout.strip()

def run(argv, cwd, out, *, extra=None, fail=False, capture=True, stderr=None):
    """No pipeline. Negative tests additionally inspect a specific diagnostic."""
    t=time.monotonic()
    print('RUN',out.name,flush=True)
    env = ENV | (extra or {})
    with out.open("xb") as f:
        err = stderr.open('xb') if stderr else sp.STDOUT
        try:
            rc=sp.run(argv,cwd=cwd,env=env,stdout=f,stderr=err).returncode
        finally:
            if stderr: err.close()
    wall=round(time.monotonic()-t,2)
    print('END',out.name,'code',rc,'seconds',wall,flush=True)
    check(rc>0 if fail else rc==0,f'unexpected exit {rc} for {out}')
    if not capture: return
    text=out.read_text()
    check(text.strip() and 'PANIC' not in text and 'Segmentation fault' not in text,
          'empty output or crash in '+out.name)
    return text

def clone_directory(src,dest):
    check(src.is_dir() and not dest.exists(),'need a library source and fresh destination')
    if sys.platform=="darwin":
        libc=ctypes.CDLL(None,use_errno=True)
        if libc.clonefile(os.fsencode(src),os.fsencode(dest),0)==0:
            return
        if dest.exists():
            raise OSError("incomplete clone")
    shutil.copytree(src,dest,symlinks=True)

def git(p,*args):
    return simple(['git','-c','core.hooksPath=/dev/null','-c','advice.detachedHead=false','-C',str(p),*args],p.parent)

def pinned(dest,url,commit,cache=None):
    check(not dest.exists(),'cannot overwrite checkout')
    dest.mkdir(parents=True)
    git(dest,'init','--quiet')
    git(dest,'remote','add','origin',url)
    if cache:
        check(git(cache,'rev-parse',commit+'^{commit}')==commit,'missing cached revision')
    git(dest,'fetch','--quiet','--no-tags','--depth=1',str(cache or url),commit)
    git(dest,'checkout','--quiet','--detach',commit)
    return pin_check(dest,url,commit)

def pin_check(p,url,commit):
    check(git(p,'rev-parse','HEAD')==commit,'wrong commit of '+p.name)
    check(git(p,'remote','get-url','origin').removesuffix(".git")==url.removesuffix(".git"),
          'wrong origin of '+p.name)
    check(not git(p,'status','--porcelain','--untracked-files=normal'),'dirty dependency '+p.name)
    return dict(name=p.name,commit=commit,url=url,tree=git(p,'rev-parse','HEAD^{tree}'))

def versions(root,alt=False):
    v,c = ("4.36.0",ALT) if alt else ("4.34.1",TOOL)
    lean = simple(["lean","--version"],root)
    lake = simple(["lake","--version"],root)
    check("version "+v+"," in lean and c in lean,'wrong Lean '+lean)
    check(v in lake and c[:7] in lake,'wrong Lake '+lake)
    check((root/"lean-toolchain").read_text().strip()=="leanprover/lean4:v"+v,"toolchain file")
    binroot = Path(simple(["lean","--print-prefix"],root))/'bin'
    return dict(lean=lean,lake=lake,platform=platform.system()+" "+platform.release()+" "+platform.machine(),
                python=platform.python_version(),git=simple(["git","--version"],root),
                binaries={n:sha(binroot/n) for n in ('lean','lake','leanchecker') if (binroot/n).is_file()})

def dependencies(root,logs,cache,alt=False):
    before=sha(root/'lake-manifest.json')
    man=json.loads((root/'lake-manifest.json').read_text())
    folder=root/man["packagesDir"]
    entries=man["packages"]
    check(len(entries)==(11 if alt else 9) and all(t['type']=='git' for t in entries),
          'unexpected dependency list')
    if cache:
        folder.parent.mkdir(exist_ok=True,parents=True)
        clone_directory(cache,folder)
    else:
        for t in entries:
            pinned(folder/t["name"],t["url"],t["rev"])
    def inspect():
        same([p.name for p in folder.iterdir() if p.is_dir()], [t["name"] for t in entries],
             "dependency folders")
        return [pin_check(folder/t["name"],t["url"],t["rev"]) for t in entries]
    details=inspect()
    report(logs/'dependencies.json',dict(manifest=before,sources=details,
            source='user-selected library copy' if cache else 'pinned git + Mathlib release cache'))
    if not cache:
        run(["lake","exe","cache","get"],root,logs/'cache.log',capture=False)
    check(before==sha(root/'lake-manifest.json') and details==inspect(),'dependency drift before build')
    def finish():
        check(before==sha(root/'lake-manifest.json') and details==inspect(),'dependency drift after build')
    return finish
