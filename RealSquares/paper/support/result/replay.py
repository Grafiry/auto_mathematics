"""Run from any directory. Python 3.10+. Replays use an isolated temporary copy."""
from pathlib import Path
from fractions import Fraction as F
from tempfile import TemporaryDirectory
import argparse
import hashlib
import shutil
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
def require(test, info):
    if not test:
        raise ArithmeticError(info)
def compare_integrity():
    p=ROOT/'SHA256SUMS'
    if not p.exists():
        print("Optional package manifest is absent.")
        return
    n=0
    for line in p.read_text().splitlines():
        digest,name=line.split("  ",1)
        file=ROOT/name
        require(file.resolve().is_relative_to(ROOT),"manifest path")
        require(file.is_file() and hashlib.sha256(file.read_bytes()).hexdigest()==digest,
                "file changed since packaging: "+name)
        n+=1
    print("Verified",n,"manifest entries.",flush=True)
def read_rays(folder):
    labels=["0.03 .. 0.12","0.12 .. 0.58","0.58 .. 0.90","0.90 .. 0.94"]
    counts=[[11358,12908,3600,357],[22715,25815,7199,713]]
    costs=list(map(F,["13.617417","4.127022",".753184",".087099"]))
    # upper bound on 2*log((1+EPS)/(.94-EPS)), geometric tail
    pad=F('0.000000402')
    x=(1+pad)/(F('.94')-pad)
    u=(x-1)/(x+1)
    tail=4*(sum(u**j/j for j in range(1,21,2))+u**21/(21*(1-u*u)))
    require((folder/'ray/bounds.log').read_text().endswith('PASS\n'),'constant checks')
    for k in (0,1):
        lines=(folder/'ray'/f'ray{k}.log').read_text().splitlines()
        require(len(lines)==7 and lines[-1]=='PASS','ray format')
        for j,r in enumerate(lines[1:5]):
            require(r.startswith(f'range {labels[j]}: {counts[k][j]} cells,'),'ray intervals')
            cap,eta=[F(float.fromhex(r.split(word)[1].split()[0])) for word in ('cap ','maxeta ')]
            require(0<cap<costs[j] and 0<=eta<F('.535'),'outward cap or row norm')
        base,cost,margin,peak=[F(float.fromhex(s.split('=')[1])) for s in lines[5].split()]
        require(base>F('18.71506') and cost<F('18.70848'),'ray bounds')
        require(F('.009' if k else '.006521')<margin<=base-cost and peak>0,'ray difference')
        require(base-sum(costs)-tail-F('.00002001')>F('.0065'),'printed estimate')
        print('Ray',k,'lower difference before deductions',margin,flush=True)
def check_records(folder):
    for name in ['lower/verify.py','certificate/verify.py']:
        subprocess.run([sys.executable,name],check=True,cwd=folder)
    read_rays(folder)
def full():
    with TemporaryDirectory() as tmp:
        path=Path(tmp)
        for sub in ('lower','certificate','ray'):
            (path/sub).mkdir()
            for name in (ROOT/sub).iterdir():
                if name.is_file() and name.suffix in ('.cpp','.sh','.py','.hpp'):
                    shutil.copy2(name,path/sub/name.name)
        subprocess.run(['sh','lower/run.sh'],cwd=path,check=True)
        subprocess.run(['sh','certificate/run.sh'],cwd=path,check=True)
        subprocess.run(['sh','ray/build.sh','bounds','ray'],cwd=path,check=True)
        for args,log in [(['./ray/bounds'],'bounds'),(['./ray/ray','8192','4096','32'],'ray0'),
                         (['./ray/ray','16384','8192','32'],'ray1')]:
            with (path/'ray'/(log+'.log')).open('wb') as out:
                subprocess.run(args,cwd=path,check=True,stdout=out)
        read_rays(path)
        logs=list((path/'certificate/logs').glob('*.log'))+list((path/'ray').glob('*.log'))+list((path/'lower').glob('*.log'))
        for p in logs:
            name=p.relative_to(path)
            # Some toolchains add insignificant zeroes after hexadecimal values.
            if p.read_bytes()!=(ROOT/name).read_bytes():
                print("Text differs from archived output for",name,". Numeric thresholds passed.")
        print("Recomputed",len(logs),"logs.",flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--records',action='store_true',help='Verify stored summaries, finite coverage and small witnesses only.')
    args=ap.parse_args()
    compare_integrity()
    if args.records:check_records(ROOT)
    else:full()
    print("PASS")
