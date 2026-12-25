#!/usr/bin/env python3
"""Local verification of the candidate. Every invocation requires a new --work directory."""
from pathlib import Path
import argparse, json, os, re, shutil, sys, time
sys.dont_write_bytecode=True
BASE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE/'checks'))
import bridge, controls, independent, ledger
from harness import check, dependencies, pinned, report, run, same, sha, simple, versions

def inputs():
    rows=(BASE/'INPUTS.sha256').read_text().splitlines()
    actual=[f.relative_to(BASE).as_posix() for folder in ('lean','compat','spec','checks','examples')
            for f in (BASE/folder).rglob('*') if f.is_file() and '__pycache__' not in f.parts]+['verify.py']
    expected={}
    for line in rows:
        digest,name=line.split('  ',1)
        check(name not in expected and re.fullmatch('[a-f0-9]{64}',digest),'invalid input record')
        expected[name]=digest
    same(actual,expected,"input list")
    for n,h in expected.items():
        check(not (BASE/n).is_symlink() and sha(BASE/n)==h,"source hash mismatch "+n)
    return sha(BASE/'INPUTS.sha256')

def legacy(root,work,source):
    if source=='github':
        base=work/'previous'
        pinned(base,"https://github.com/jrusakie/erdos-278",ledger.PIN)
        source=base/'lean'
    src=Path(source).expanduser().resolve()
    for r in ledger.read('legacy.modules'):
        name,digest=r.split('\t')
        f=ledger.rel(name)
        p=BASE/'checks/Legacy.lean' if name=='Legacy' else src/f
        check(sha(p)==digest,"older source mismatch "+str(f))
        (root/f).parent.mkdir(exist_ok=True,parents=True)
        shutil.copyfile(p,root/f)
    with (root/'lakefile.toml').open('a') as f:
        f.write('\n[[lean_lib]]\nname = "Erdos278"\n\n[[lean_lib]]\nname = "Legacy"\n')

def build(root,logs,old,cache):
    report(logs/'platform.json',versions(root))
    mods,roots=ledger.validate(root,old)
    finish=dependencies(root,logs,cache)
    check(not (root/'.lake/build/lib/lean').exists(),'project already compiled')
    targets=['Frontier','Interface'] + (['Legacy'] if old else [])
    msg=run(['lake','build',*targets],root,logs/'build.log')
    check('Build completed successfully' in msg and 'uses `sorry`' not in msg,"build result")
    compiled=controls.built(root,mods)
    report(logs/'objects.json',compiled)
    finish()
    ax,text=controls.audit(root,logs,roots,old)
    controls.negatives(root,logs,roots,text)
    n=controls.replay(root,logs,mods,old)
    counts=controls.fresh(root,logs,roots,old)
    nodes=controls.graph_audit(logs,roots,counts,ax)
    check(compiled==controls.built(root,mods),'object drift')
    ledger.validate(root,old)
    return roots,nodes,dict(modules=n,roots=len(roots),empty_kernel=len(nodes),
             axioms=sorted(ledger.ALLOWED),primary=controls.PRINCIPAL,witness=controls.WITNESS)

def official(work,logs,cache):
    # This project has its own toolchain and imports. Neither the upstream
    # module nor Cross is loaded by the candidate, its replay or its export.
    root=work/'cross'
    out=logs/'fc'
    out.mkdir()
    shutil.copytree(BASE/'compat',root)
    bridge.make_core(root,BASE/'lean')
    (root/'Cross.lean').write_text(bridge.generate(external=True))
    report(out/'platform.json',versions(root,True))
    finish=dependencies(root,out,cache,True)
    official=root/'.lake/packages/formal_conjectures'
    check(simple(['git','rev-parse','HEAD'],official)==bridge.FC and
          sha(official/'FormalConjectures/ErdosProblems/278.lean')==bridge.DIGEST,"upstream FC revision")
    msg=run(['lake','build','+Cross'],root,out/'build.log')
    check('Build completed successfully' in msg,'upstream comparison failed')
    names=['Frontier.'+n for n in bridge.CORE]+['Cross']
    compiled=controls.built(root,names)
    report(out/'objects.json',compiled)
    # Inspect the candidate in a fresh consumer that does not import Cross.
    inquiries='\n'.join(['#print axioms '+n.replace('Erdos278.','Answer278.')
                          for n in controls.PRINCIPAL+[controls.WITNESS]])
    ax=controls.lean(root,out,'CrossAxioms','import Frontier.Minimum\n'+inquiries+'\n')
    new=controls.axioms(ax,[n.replace('Erdos278.','Answer278.') for n in controls.PRINCIPAL+[controls.WITNESS]])
    report(out/'axioms.json',new)
    finish()
    return dict(revision=bridge.FC,sha256=bridge.DIGEST,comparedModules=names,
                scope="eleven core modules, renamed namespaces, disjoint statement comparison only")

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work',type=Path,required=True,help='new directory outside the package')
    parser.add_argument('--packages',type=Path,help='local pinned 4.34.1 .lake/packages to copy')
    parser.add_argument('--legacy',metavar='LEAN_DIR_OR_github',help='check the earlier formula too')
    parser.add_argument('--cross',action='store_true',help='also link the original FC declarations with Lean 4.36')
    parser.add_argument('--fc-packages',type=Path,help='private copy source for the 4.36.0 .lake/packages')
    parser.add_argument('--nanoda',action='store_true',help='also check the full export with Rust')
    parser.add_argument('--checker-cache',type=Path,help='local repositories nanoda_lib and lean4export')
    a=parser.parse_args()
    check(a.cross or not a.fc_packages,'--fc-packages requires --cross')
    check(a.nanoda or not a.checker_cache,'--checker-cache requires --nanoda')
    start=time.monotonic()
    work=a.work.expanduser().resolve()
    check(not work.exists() and not work.is_relative_to(BASE),'need a new empty --work path outside the package')
    check(sys.version_info>=(3,10),'use Python 3.10+')
    def path(p): return p.expanduser().resolve() if p else None
    h=inputs()
    work.mkdir(parents=True)
    logs=work/'logs'
    logs.mkdir()
    print("New verification workspace",work,flush=True)
    root=work/'proof'
    shutil.copytree(BASE/'lean',root)
    if a.legacy: legacy(root,work,a.legacy)
    old=bool(a.legacy)
    tests=run([sys.executable,'-B','review.py'],BASE/'examples',logs/'examples.json')
    check(json.loads(tests)==json.loads((BASE/'examples/expected.json').read_text()),
          'example report mismatch')
    roots,nodes,done=build(root,logs,old,path(a.packages))
    done['inputs_sha256']=h
    done['comparison']=ledger.PIN if old else None
    done['export']=independent.verify(root,work/'rust',logs,path(a.checker_cache),old,roots,nodes) if a.nanoda else None
    done['upstream']=official(work,logs,path(a.fc_packages)) if a.cross else None
    check(inputs()==h,'input drift')
    done['seconds']=round(time.monotonic()-start,2)
    done['logs']={p.relative_to(logs).as_posix():sha(p) for p in sorted(logs.rglob('*')) if p.is_file()}
    report(work/'receipt.json',done)
    print("LOCAL CHECKS PASSED",json.dumps({k:done[k] for k in ('modules','roots','empty_kernel','seconds')}),
          "legacy="+str(old),"cross="+str(a.cross),"nanoda="+str(a.nanoda))
if __name__=='__main__': main()
