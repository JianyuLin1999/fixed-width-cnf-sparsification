#!/usr/bin/env python3
"""Compile every frozen Lean source in an empty project, audit declarations and kernel-replay modules."""
import argparse, concurrent.futures, hashlib, json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ALLOWED = ['propext','Classical.choice','Quot.sound']
CORE = {'UpperThreshold','UpperRate','UpperCost','UpperBridge','UpperSubclause','UpperSubclauseRate','UpperFinal','UpperCanonical','UpperReviewMain','UpperReviewGrid'}
ENDS = ['ExactWidth.Upper.occurrence_upper','ExactWidth.Upper.eq54',
        'ExactWidth.Upper.density_tight','ExactWidth.Upper.density_tight_log2',
        'ExactWidth.Upper.canonical_parameter','ExactWidth.Upper.canonical_eq54',
        'ExactWidth.Review.positive_density_lower_log2','ExactWidth.Review.manuscript_theorem_one',
        'ExactWidth.GridReview.manuscript_theorem_two']
ENDS += ['ExplicitCNF.Signed.field_signed_sample', 'ExplicitCNF.holes_iff_dimacs',
         'ExplicitCNF.dimacsIndex_val', 'ExplicitCNF.dimacsClauseCount', 'ExplicitCNF.one_piece',
         'ExplicitCNF.cover_bound', 'ExplicitCNF.Scale.explicit_all_real_polyk',
         'ExplicitCNF.Scale.explicit_all_real', 'ExplicitCNF.Scale.explicit_density_lower_polyk',
         'ExplicitCNF.Scale.explicit_density_lower', 'ExplicitCNF.Aux.elim_aux_cover',
         'ExplicitCNF.Aux.aux_to_same_var', 'ExplicitCNF.Release.family_density_lower_polyk',
         'ExplicitCNF.Release.family_density_lower', 'ExplicitCNF.Release.aux_family_density_lower_log2',
         'ExplicitCNF.Release.aux_eps_density_lower_log2',
         'ExplicitCNF.Release.explicit_density_tight_polyk_log2',
         'ExplicitCNF.Release.explicit_density_tight_log2']
def check_sources(root):
    rows = {}
    for line in (root/'checks/source-sha256.txt').read_text().splitlines():
        digest,name=line.split('  ',1)
        path=Path(name)
        need(not path.is_absolute() and '..' not in path.parts and name not in rows,
             'Invalid source inventory entry '+name)
        need(re.fullmatch('[0-9a-f]{64}',digest), 'Invalid SHA-256 in '+name)
        rows[name]=digest
        actual=root/path
        need(actual.is_file() and not actual.is_symlink() and sha(actual)==digest,
             'Missing or modified release source '+name)
    return rows

def need(check, msg):
    if not check: raise ValueError(msg)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p): return json.loads(p.read_bytes())
def modpath(n):
    need(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*",n), 'Invalid module name '+n)
    return Path(*n.split('.')).with_suffix('.lean')
def inventory(root):
    rows=check_sources(root)
    v,l = load(root/'upstream.json')['modules'],load(root/'lower.json')
    u=sorted(p.stem for p in root.glob('Upper*.lean'))
    need(len(v)==151 and len(l)==57 and CORE==set(u),'Partial source collection')
    for group,path,info in [('vendor',root/'vendor',{k:x['source_sha256'] for k,x in v.items()}),
                            ('lower',root/'lower',l)]:
        need(set(path.rglob('*.lean'))=={path/modpath(k) for k in info},'Unexpected source inventory '+group)
        for k,h in info.items():
            need(sha(path/modpath(k))==h,'Digest mismatch '+k)
    paths={root/f for f in rows if f.startswith('explicit/') and f.endswith('.lean')}
    need(len(paths)==24 and paths==set((root/'explicit').rglob('*.lean')),
         'Unexpected explicit source inventory')
    names=sorted(p.stem for p in paths if p.stem!='ExplicitRelease')
    need(len(names)==23 and (root/'explicit/ExplicitRelease.lean') in paths,'Missing explicit release theorem')
    groups={'vendor':sorted(v),'lower':sorted(l),'upper':u,'explicit':names,'release':['ExplicitRelease']}
    names=sum(groups.values(),[])
    for m in names: modpath(m)
    need(len(names)==len(set(names)),'Overlapping module names')
    return groups
def config(groups):
    f='''name = "sparsification"
version = "1.2.0"
defaultTargets = ["ImportedSparsification", "CheckedLower", "CheckedUpper", "CheckedExplicit"]

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "0df444a360eaa60ab8c11dca51a86af692955474"
'''
    for n,p,g,o in [('ImportedSparsification','vendor','vendor','moreLeanArgs = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-Dpp.unicode.fun=true", "-Dexponentiation.threshold=2048"]'),('CheckedLower','lower','lower','leanOptions = { warningAsError = true }'),('CheckedUpper','.','upper','leanOptions = { warningAsError = true }')]:
        f+='\n[[lean_lib]]\nname = '+json.dumps(n)+'\nsrcDir = '+json.dumps(p)+'\nroots = '+json.dumps(groups[g])+'\n'+o+'\n'
    f+='\n[[lean_lib]]\nname = "CheckedExplicit"\nsrcDir = "explicit"\nroots = '+json.dumps(sorted(groups['explicit']+groups['release']))+'\nleanOptions = { warningAsError = true }\n'
    return f
def cleanenv():
    env=os.environ.copy()
    for k in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LAKE_PACKAGES_DIR','LAKE_BUILD_DIR','ELAN_TOOLCHAIN'):
        env.pop(k,None)
    env['TERM']='dumb'
    env['PYTHONDONTWRITEBYTECODE']='1'
    return env
def run(root,env,cmd):
    print('$ '+' '.join(map(str,cmd)),flush=True)
    p=subprocess.Popen(cmd,cwd=root,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    out=[]
    for line in p.stdout: print(line,end='',flush=True); out.append(line)
    need(p.wait()==0,'Command failed: '+' '.join(map(str,cmd)))
    return ''.join(out)
def prep(project,packages,env):
    g=inventory(ROOT)
    need((ROOT/'lakefile.toml').read_text()==config(g),'Lake module inventory or build options changed')
    for n in ('lake-manifest.json','lean-toolchain','lakefile.toml'):
        shutil.copyfile(ROOT/n,project/n)
    for key,folder in [('vendor','vendor'),('lower','lower'),('upper',''),('explicit','explicit'),('release','explicit')]:
        for m in g[key]:
            p=Path(folder)/modpath(m)
            (project/p).parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(ROOT/p,project/p)
    rv=(project/'lean-toolchain').read_text().strip().split(':v')[-1]
    need('version '+rv+',' in run(project,env,['lean','--version']),'Wrong Lean toolchain')
    run(project,env,['lake','--version'])
    if packages:
        (project/'.lake').mkdir()
        (project/'.lake/packages').symlink_to(packages.resolve(strict=True),target_is_directory=True)
        print('Trusted prebuilt third-party packages only. No local proof objects copied.',flush=True)
    else:
        run(project,env,['lake','exe','cache','get'])
    pkgs=load(project/'lake-manifest.json')['packages']
    for pkg in pkgs:
        r=project/'.lake/packages'/pkg['name']
        for args,expected in [(['rev-parse','HEAD'],pkg['rev']), (['status','--porcelain','--untracked-files=no'],'')]:
            result=subprocess.check_output(['git','-C',str(r),*args],text=True,env=env)
            need(result.strip()==expected,'Unpinned or modified dependency '+pkg['name'])
        print('dependency',pkg['name'],pkg['rev'],flush=True)
    return g
def declarations(root,env,groups):
    names=sum(groups.values(),[])
    calls='\n'.join('import '+n for n in names)+'\nimport Lean.Util.CollectAxioms\n'
    calls+='''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for mod in #[MODULE_NAMES] do
    let some idx := env.getModuleIdx? mod | throwError "Missing {mod}"
    let members := env.header.moduleData[idx.toNat]!.constNames
    let mut th := 0
    for c in members do
      let some info := env.find? c | throwError "Missing {c}"
      if info matches .axiomInfo _ then throwError "Local axiom {c}"
      let used ← Lean.collectAxioms c
      unless used.all allowed.contains do throwError "Unexpected dependency {c}: {used}"
      if info matches .thmInfo _ then th := th+1
    logInfo m!"AUDITED {mod}: {th} theorems, {members.size} declarations"
'''.replace('MODULE_NAMES',','.join('`'+n for n in names))
    for n in ENDS: calls+='#check '+n+'\n#print axioms '+n+'\n'
    (root/'ReleaseAudit.lean').write_text(calls)
    out=run(root,env,['lake','env','lean','-DwarningAsError=true','ReleaseAudit.lean'])
    rows=re.findall(r'AUDITED ([\w.]+): (\d+) theorems, (\d+) declarations$',out,re.M)
    need(len(rows)==len(names) and {m for m,_,_ in rows}==set(names),'Incomplete axiom audit')
    for n in ENDS: need("'"+n+"' depends on axioms:" in out,'Unprinted endpoint '+n)
    return {m:{'theorems':int(t),'declarations':int(a)} for m,t,a in sorted(rows)}
def replay(root,env,groups,jobs):
    names=sum(groups.values(),[])
    # Separate bounded-size processes also bound the resident memory held by Lean.
    # Each module is passed to replayFromImports exactly once, including private data.
    chunks=[names[i:i+8] for i in range(0,len(names),8)]
    def batch(pair):
        i,mods=pair
        p=root/f'ReplayBatch{i}.lean'
        p.write_text('import LeanChecker\n#eval do\n'+'\n'.join(
            '  replayFromImports `'+n+'\n  IO.println "replayed '+n+'"' for n in mods)+'\n')
        r=subprocess.run(['lake','env','lean','-DwarningAsError=true',p.name],cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if r.returncode: raise RuntimeError(r.stdout+'\nFailed batch '+str(i))
        done=re.findall(r'^replayed ([\w.]+)$',r.stdout,re.M)
        need(done==mods,'Incomplete replay batch '+str(i)+'\n'+r.stdout)
        return done
    checked=[]
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        for fut in concurrent.futures.as_completed([pool.submit(batch,x) for x in enumerate(chunks)]):
            for n in fut.result():
                print('replayed '+n,flush=True)
                checked.append(n)
    need(sorted(checked)==sorted(names),'Incomplete replay')
    return sorted(checked)
def verify(project,env,groups,jobs):
    run(project,env,['lake','build'])
    tab=declarations(project,env,groups)
    done=replay(project,env,groups,jobs)
    result={'toolchain':(project/'lean-toolchain').read_text().strip(),
            'dependencies':{x['name']:x['rev'] for x in load(project/'lake-manifest.json')['packages']},
            'upstream_commit':load(ROOT/'upstream.json')['commit'],
            'allowed_axioms':ALLOWED,'endpoints':ENDS,'per_module':tab,'replayed':done,
            'groups':{k:{'modules':len(ms),'theorems':sum(tab[n]['theorems'] for n in ms),
                         'declarations':sum(tab[n]['declarations'] for n in ms)} for k,ms in groups.items()}}
    need(result['groups']['lower']['theorems']==656,'Earlier lower-bound inventory changed')
    print('PASS: clean build, axiom audit and kernel replay. '+json.dumps(result['groups'],sort_keys=True),flush=True)
    return result
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--packages',type=Path,help='built third-party Lake packages at the locked revisions')
    ap.add_argument('--summary-json',type=Path)
    ap.add_argument('--jobs',type=int,default=4,help='simultaneous kernel replay batches')
    args=ap.parse_args();need(1<=args.jobs<=16,'jobs must be in [1,16]')
    env=cleanenv()
    with tempfile.TemporaryDirectory(prefix='fixed-width-upper-clean-') as tmp:
        project=Path(tmp)
        print('Starting in an empty project. The Lake build includes the explicit construction, the signed upper bound and the imported sources.',flush=True)
        groups=prep(project,args.packages,env)
        result=verify(project,env,groups,args.jobs)
        for options,name in [([], 'check-explicit.json'),(['--dimacs'],'dimacs-check.json')]:
            out=subprocess.check_output([sys.executable,str(ROOT/'generator/check-explicit.py'),*options],cwd=project,env=env)
            need(json.loads(out)==load(ROOT/'generator'/name),'Generator mismatch '+name)
            print('MATCH',name,flush=True)
        result['generator_examples']=['check-explicit.json','dimacs-check.json']
        need(result==load(ROOT/'checks/lean-verification.json'), 'Results differ from recorded release audit')
        print('PASS: all 242 modules recompiled, axiom-audited and replayed; both generator checks match.',flush=True)
        if args.summary_json: args.summary_json.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
if __name__=='__main__': main()
