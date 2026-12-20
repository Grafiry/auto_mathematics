"""CPU-only reproduction of the 0.4345 paper and two independent checks."""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
import re
import sys,os,subprocess,argparse
if not __debug__:raise RuntimeError('assertions required')
root=Path(__file__).resolve().parent
panels=root/'verification/panels'
integrals=root/'verification/integrals'
def checkfiles(path,manifest):
    count=0
    for pair in (path/manifest).read_text().splitlines():
        h,n=pair.split('  ',1)
        f=(path/n).resolve()
        assert f.is_relative_to(root) and sha256(f.read_bytes()).hexdigest()==h,n
        count+=1
    assert count
    print('Checked',count,'file digests in',path.relative_to(root),flush=True)
def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--primary-only',action='store_true',help='repeat only the article’s programs')
    opt=cli.parse_args()
    checkfiles(root,'SHA256SUMS')
    new=(root/'short-p2.tex').read_text()
    labels=re.findall(r'\\label\{([^}]+)\}',new)
    assert len(set(labels))==len(labels)
    assert set(re.findall(r'\\(?:eq)?ref\{([^}]+)\}',new))<=set(labels)
    refs=set(re.findall(r'\\bibitem\{([^}]+)\}',new))
    for group in re.findall(r'\\cite(?:\[[^]]*\])?\{([^}]+)\}',new):
        assert set(group.split(','))<=refs,group
    assert r'\gg H/\log X' in new
    assert r'Let $\Omega$ count prime factors with multiplicity.' in new
    assert r'For all sufficiently large real $X$, with $H=X^{0.4345}$' in new
    assert r'X<j<X+H,\ \Omega(j)\le2' in new
    with TemporaryDirectory() as d:
        def execute(cmd):
            return subprocess.check_output(cmd,cwd=d,text=True)
        def py(f,*args):
            return execute([sys.executable,'-E','-B',str(f),*args])
        def cpp(f,*flags):
            out=Path(d)/f.stem
            execute([os.environ.get('CXX','c++'),'-O2','-std=c++17','-ffp-contract=off','-fno-fast-math',*flags,f,'-o',out])
            return execute([out])
        def compare(v,fn):
            if v!=(fn).read_text():raise RuntimeError('mismatch '+str(fn))
            print('Matched',fn.relative_to(root),flush=True)
        v=cpp(root/'cert.cpp','-frounding-math')
        assert 'PASS:' in v
        print(v,flush=True)
        q=py(root/'arithmetic.py')
        assert 'margin 36666550689' in q and '9582389789272' in q and '9545723238583' in q and 'PASS' in q
        print(q,flush=True)
        if opt.primary_only:return
        for r,tests in [(panels,['finite_checks','powers']),(integrals,['local_checks','powers'])]:
            for t in tests:compare(py(r/(t+'.py')),r/(t+'.log'))
        compare(cpp(panels/'integral_check.cpp'),panels/'integral_check.log')
        other=py(panels/'panels_check.py')
        assert 'B grid' in other
        compare(other,panels/'panels_check.log')
        clock=cpp(integrals/'independent_integrals.cpp')
        compare(clock,integrals/'independent_integrals.log')
        (Path(d)/'independent_integrals.log').write_text(clock)
        compare(py(integrals/'independent_comparison.py'),integrals/'independent_comparison.log')
        compare(py(integrals/'independent_comparison.py','750','128'),integrals/'independent_full.log')
        print('PASS including both independent implementations.')
if __name__=='__main__':main()
