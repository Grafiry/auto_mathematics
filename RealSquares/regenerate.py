#!/usr/bin/env python3
"""Regenerate the data-bearing Lean files in an isolated directory.

No changes are made to the release. This compares heuristic input generators
against the data in the proof. The actual validation is internal to Lean.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import csv
import hashlib
import re
import shutil
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
def require(b,why):
    if not b: raise ValueError(why)
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

with TemporaryDirectory(prefix='real-square-data-') as tmp:
    d=Path(tmp)
    for sub in ('research','Ptwo','tools'):
        (d/sub).mkdir()
    for p in (ROOT/'tools').glob('*.py'):
        shutil.copy2(p,d/'tools'/p.name)
    for f in ['high_checker','high_witness','high_generate','finish_generate']:
        shutil.copy2(ROOT/'research'/f'{f}.py',d/'research'/f'{f}.py')
    shutil.copy2(ROOT/'Ptwo/SmallWideVerified.lean', d/'Ptwo/SmallWideVerified.lean')
    names=set()
    def compare(p):
        key=str(p.relative_to(d))
        f=ROOT/key
        require(f.is_file() and digest(p)==digest(f),'candidate generator disagrees with '+key)
        print('match',key,digest(p),flush=True)
        names.add(key)
    def step(f,cwd=d):
        p=d/f
        print('running',f,flush=True)
        run=subprocess.run([sys.executable,'-E','-B',p],cwd=cwd,text=True,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if run.returncode: print(run.stdout);run.check_returncode()
        return run.stdout
    step('tools/small.py')
    step('tools/dickman.py')
    step('tools/moment.py')
    step('tools/groups.py',d/'research')
    compare(d/'research/high-scenes.csv')
    step('research/high_witness.py')
    compare(d/'research/high-witness.csv')
    step('research/high_generate.py')
    records=step('tools/certify_early.py')
    totals=step('research/finish_generate.py')
    for p in sorted((d/'Ptwo').glob('*.lean')):
        if p.name!='SmallWideVerified.lean': compare(p)
    parts=re.findall(r'^(\d+) n(\d+) m(\d+) ops (\d+)',records,re.M)
    margins=re.findall(r'^(\d+) income (\d+) debit (\d+) slack (\d+)',totals,re.M)
    require(len(parts)==len(margins)==19,'missing price group')
    print('group,rows,inner_limit,inner_cells,income,debit,slack')
    for (i,r,m,c),(j,inc,spent,extra) in zip(parts,margins):
        require(i==j and int(inc)-int(spent)==int(extra)>0, 'debit comparison')
        print(','.join([i,r,m,c,inc,spent,extra]))
    with (d/'research/high-witness.csv').open() as inp:
        high=list(csv.DictReader(inp))
    require(len(high)==72 and all(int(r['margin'])>=0 for r in high),'high budget')
    print('high',len(high),'inner cells',sum(int(r['active']) for r in high),
          'main cells',sum(int(r['rows'])*int(r['cuts']) for r in high))
    print('middle',len(parts),'inner cells',sum(int(r[-1]) for r in parts))
    print('minimum budget slack in units of 1e-10',min(int(r[-1]) for r in margins))
    print('PASS',len(names),'regenerated files. This is a consistency check only.')
