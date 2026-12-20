"""Replay the independent phase and gap calculations, using only standard Python."""
from pathlib import Path
from fractions import Fraction as Q
import argparse,subprocess,sys,re,hashlib
if not __debug__:raise RuntimeError('unoptimized Python is required')
base=Path(__file__).resolve().parent
def tight(s):return re.sub(r'\s+','',s)
def input_check(sieve):
    tex=(base/'gaps.tex').read_text()
    rel=set(re.findall(r'\\(?:eq)?ref\{(.*?)\}',tex));lab=re.findall(r'\\label\{(.*?)\}',tex)
    assert len(lab)==len(set(lab)) and rel<=set(lab)
    refs=set(re.findall(r'\\cite(?:\[[^]]*\])?\{([^}]*)\}',tex))
    assert refs==set(re.findall(r'\\bibitem\{([^}]*)\}',tex))
    assert r'\cite[Theorem~1]{sieve}' in tex
    title='An upper bound for primes in intervals of square-root length'
    assert tight(title) in tight(tex)
    statement=r'\limsup_{z\to\infty}\frac{\bigl(\pi(z+\sqrt z)-\pi(z)\bigr)\log z}{\sqrt z}\le 3.'
    assert tight(statement) in tight(tex.split(r'\label{iw}')[1].split(r'\end{equation}')[0])
    if sieve:
        raw=sieve.read_text()
        assert title in raw
        first=raw.split(r'\begin{theorem}',1)[1].split(r'\end{theorem}',1)[0]
        assert tight(statement) in tight(first) and 'Unconditionally' in first
        print('Theorem 1 comparison with the square-root sieve source passed.')
    else:print('Used the unconditional square-root interval estimate as the cited external input.')
    for i in ['0.935043','0.7485832','0.03129456','0.772481',r'\frac{874946851347}{1132645400000}']:
        assert i in tex,i
    q=Q('.935043')*Q('.7485832')/(1-3*Q('.03129456'))
    assert q==Q(874946851347,1132645400000)
    assert Q('.772481')-q==Q(249863,1415806750000)>0
    print('No unresolved TeX labels, and positive exact margin',Q('.772481')-q,flush=True)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sieve',type=Path,help='also match the external input to the first theorem of the named TeX file')
    a=p.parse_args()
    if (base/'SHA256SUMS').exists():
        for l in (base/'SHA256SUMS').read_text().splitlines():
            h,n=l.split('  ',1)
            assert (base/n).resolve().is_relative_to(base) and hashlib.sha256((base/n).read_bytes()).hexdigest()==h,n
    input_check(a.sieve)
    for name in ['verify','verification/phase_checks','verification/antiderivatives','verification/quadrature']:
        f=base/(name+'.py')
        result=subprocess.check_output([sys.executable,'-E','-B',f.name],cwd=f.parent,text=True)
        assert result==f.with_suffix('.log').read_text() and result.strip().endswith('PASS'),name
        print(name,'PASS',flush=True)
    print('PASS on the finite arithmetic and source checks.')
if __name__=='__main__':main()
