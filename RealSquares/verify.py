#!/usr/bin/env python3
"""Serial, clean build and theorem audit. Python >=3.9, no Python packages."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import sys
import shutil

root = Path(__file__).resolve().parent
os.chdir(root)
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--resume', type=Path, help='existing private build, for diagnostic use only')
p.add_argument('--no-git', action='store_true', help='allow matching dependency sources provided without Git')
args = p.parse_args()
local = root/'.local'
local.mkdir(exist_ok=True)
libfile = local/'packages'
packages = Path(libfile.read_text().strip()) if libfile.is_file() else root/'.lake/packages'
def run(*cmd, **opts):
    print('+', ' '.join(str(x) for x in cmd), flush=True)
    return subprocess.run(cmd, text=True, check=True, **opts)
def capture(*cmd):
    return subprocess.check_output(cmd,text=True).strip()
def need(h, reason):
    if not h:
        raise SystemExit(reason)
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
version = capture('lean','--version')
print(version, flush=True)
need('version '+Path('lean-toolchain').read_text().strip().split(':v')[-1]+',' in version,'wrong toolchain')
manifest = json.loads(Path('lake-manifest.json').read_text())
deps = []
for e in manifest['packages']:
    d = packages/e['name']
    need(e['name']!='mathlib' or (d/'.lake/build/lib/lean').is_dir(), f"build or obtain the mathlib cache first ({e['name']})")
    if not args.no_git:
        ref = capture('git','--no-optional-locks','-C',d,'rev-parse','HEAD')
        need(ref == e['rev'], f"{e['name']} revision differs")
        need(not capture('git','--no-optional-locks','-C',d,'status','--porcelain','-uno'),
             f"tracked changes in {e['name']}")
    print(e['name'], e['rev'], 'source checked' if not args.no_git else 'source check omitted')
    if (d/'.lake/build/lib/lean').is_dir(): deps.append(d/'.lake/build/lib/lean')

sources = [Path('Ptwo.lean'), *sorted(Path('Ptwo').rglob('*.lean'))]
mapping = {'.'.join(f.with_suffix('').parts):f for f in sources}
project = set(mapping)
forbidden = re.compile(r'\b(?:sorry|admit|axiom|opaque|constant|unsafe|partial|implemented_by|extern|native_decide|ofReduceBool|trustCompiler|run_tac|run_cmd|run_elab|elab|macro)\b|#eval\b')
order, active = [], set()
before = {str(f):digest(f) for f in sources}
def visit(m):
    if m in order: return
    need(m not in active,'dependency cycle')
    active.add(m)
    txt = mapping[m].read_text()
    # Conservative additional textual screen. The kernel and axiom output are decisive.
    for raw in re.sub(r'/\-.*?\-/','',txt,flags=re.S).splitlines():
        if forbidden.search(raw.split('--')[0]) and not raw.strip().startswith(('/-','*')):
            raise SystemExit(f'unexpected proof construct in {m}: {raw}')
    for imp in re.findall(r'^import\s+(\S+)',txt,re.M):
        if imp in project:
            visit(imp)
        else:
            need(imp.startswith('Mathlib.'),f'unexpected import: {imp}')
    active.remove(m)
    order.append(m)
visit('Ptwo')
need(project == set(order),'unreachable sources: '+str(project-set(order)))
out = args.resume.resolve() if args.resume else Path(tempfile.mkdtemp(prefix='checked-',dir=local))
print('Output directory', out.relative_to(root) if root in out.parents else out,flush=True)
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[out,*deps])),
           LEAN_SYSROOT=str(Path(capture('elan','which','lean')).parent.parent) if shutil.which('elan') else capture('lean','--print-prefix'), LEAN_NUM_THREADS='1')
cmd = ['lean','-j1','-DElab.async=false','-DautoImplicit=false','-DwarningAsError=true']
changed = set()
for i,m in enumerate(order,1):
    f = mapping[m]
    dest = out/f.with_suffix('.olean')
    if args.resume and dest.exists() and not changed and dest.stat().st_mtime >= f.stat().st_mtime:
        continue
    changed.add(m)
    dest.parent.mkdir(parents=True,exist_ok=True)
    print(f'{i}/{len(order)} {m} {before[str(f)]}', flush=True)
    run(*cmd,'-o',str(dest.relative_to(root)) if root in dest.parents else dest, f,env=env)
need(args.resume or len(changed)==len(sources),'incomplete rebuild')
print('Clean source modules:', len(changed) if not args.resume else 'diagnostic resume')
def log_run(path):
    r = run(*cmd,path,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    return r.stdout
try:
    r = log_run('audit/Replay.lean')
    print(r,end='')
    need(f'project modules {len(order)},' in r and 'kernel replay PASS:' in r and
         '11 generated recursive implementations excluded' in r and
         ' 0 compiler helpers present in replay environment' in r,'unexpected replay result')
    names = set()
    checked = 0
    empty = 0
    for f in sorted(Path('test').glob('*.lean')):
        r = log_run(f)
        if f.name=='accept.lean': print(r)
        for nm in re.findall(r"^'([^']+)' does not depend on any axioms$",r,re.M):
            empty += 1
            checked += 1
            names.add(nm)
        for nm,ax in re.findall(r"'(.*?)' depends on axioms: \[([^\]]*)\]", r):
            got = {n.strip() for n in ax.split(',') if n.strip()}
            need(got <= {'Classical.choice','propext','Quot.sound'},f'unexpected axiom: {nm} {got}')
            checked += 1
            names.add(nm)
        print(f.name, 'passed', flush=True)
    for n in ['real_squares','quantitative_real_squares','integer_squares','large_range',
              'Early.result','Finish.exactRows','localBound','massBound','High.checked',
              'MTable.certified','DickTable.certified','Boost.verified','bilinearHalfBound']:
        need('Ptwo.'+n in names,f'missing axiom audit {n}')
except subprocess.CalledProcessError as e:
    print(e.stdout or '')
    raise
need(before == {str(f):digest(f) for f in sources},'proof sources changed while checking')
print(f'{checked} axiom checks on {len(names)} distinct declarations, {empty} with no axioms')
print('All remaining checks use only standard axioms.')
print('PASS', 'full clean build' if not args.resume else 'diagnostic build',
      'with explicit literature assumptions. No mathematical premise was discharged by this script.')
(local/'last-good').write_text(str(out)+'\n')
