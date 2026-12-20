#!/usr/bin/env python3
"""Check the real-square theorem. The default regenerates both certificates, serially."""
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SUPPORT = ROOT / 'support'
PRIMARY = SUPPORT / 'result'
REAL = SUPPORT / 'real-extension'
FIXED = SUPPORT / 'coordinator' / 'integer-audit'
FIXED_CHECK = FIXED / 'check_bounds.py'
MANIFEST = 'd5998a620287560e7db457a7a898cd62f657f033743efd687fec487a45e201e3'
PYTHON = (sys.executable, '-E', '-B')
SCALE = 2**48
DEBITS = Q('0.000020') + Q('0.00000001')
# For L >= 14 the normalized translation loss is < (8/5)*14/2^42.
LOSS = Q(8, 5)*14/2**42
# Left, right, mesh, primary log name, minimum numerator of the independent check.
PANELS = [
    (14, 35, 128, 'lower/log-range.log', 37627454313707),
    (35, 180, 128, 'certificate/logs/local-035-180.log', 2908586246383),
    (180, 200, 128, 'certificate/logs/local-180-200.log', 1464063982832),
    (200, 300, 64, 'certificate/logs/bulk-200-300.log', 2516796628623),
    (300, 450, 64, 'certificate/logs/bulk-300-450.log', 2319880568257),
    (450, 600, 64, 'certificate/logs/bulk-450-600.log', 6522435528174),
]


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def run(*args, cwd=ROOT, expected=None):
    # Keep logs portable when replayed from a differently named directory.
    def display(argument):
        if argument == sys.executable:
            return 'python3'
        if isinstance(argument, Path):
            if argument.is_relative_to(SUPPORT):
                return str(argument.relative_to(ROOT))
            if argument.is_absolute():
                return argument.name
        return str(argument)
    location = str(cwd.relative_to(ROOT)) if cwd.is_relative_to(SUPPORT) else '.'
    print(f'[{location}]', ' '.join(map(display, args)), flush=True)
    result = subprocess.run(args, cwd=cwd, text=True, check=True,
                            stdout=subprocess.PIPE if expected else None)
    if expected:
        print(result.stdout, end='', flush=True)
        require(result.stdout.splitlines() == expected.read_text().splitlines(),
                f'output differs from {expected}')


def integrity():
    manifest = SUPPORT / 'SHA256SUMS'
    require(hashlib.sha256(manifest.read_bytes()).hexdigest() == MANIFEST,
            'archive manifest changed')
    files = set()
    for row in manifest.read_text().splitlines():
        digest, name = row.split('  ', 1)
        file = (SUPPORT/name).resolve()
        require(file.is_relative_to(SUPPORT) and file not in files, name)
        require(hashlib.sha256(file.read_bytes()).hexdigest() == digest, name)
        files.add(file)
    require(len(files) == 57, 'incomplete archive')
    print(f'Checked {len(files)} archived files.', flush=True)


def check_real_count(fixed):
    """Apply the actual panel-dependent denominator to each independent lower margin."""
    require(Q('0.16')*Q('1.203') < Q('0.2'), 'Poisson bound')
    require(Q(3, 8) < 14*Q('.03') and Q('.005')/Q('1.03') == Q(1, 206),
            'uniform denominator')
    require(Q(1, 206)-LOSS > Q(1, 210), 'uniform count')
    source = (ROOT / 'squares.tex').read_text()
    printed = re.findall(r'\{\[(\d+),(\d+)\]\}&(\d+)&\[([\d.]+),([\d.]+)\]&([\d.]+)', source)
    require(len(printed) == len(PANELS), 'finite table in squares.tex')
    count = 0
    for (a, b, mesh, filename, expected), table in zip(PANELS, printed):
        exact = []
        for line in (PRIMARY/filename).read_text().splitlines():
            fields = line.partition('#')[0].split()
            if fields:
                lo, hi = (Q(int(t), mesh) for t in fields[:2])
                exact.append((Q(float.fromhex(fields[-1])), lo, hi))
        aa, bb, n, l, h, threshold = map(Q, table)
        gain, u, v = min(exact)
        require((aa, bb, n, l, h) == (a, b, len(exact), u, v) and gain > threshold,
                f'printed least favorable panel for {a}..{b}')
        rows = (fixed/'logs'/f'slabs-{a}-{b}.txt').read_text().splitlines()[:-1]
        require(len(rows) == len(exact), 'fixed panel count')
        minimum = None
        for line, (primary, left, right) in zip(rows, exact):
            fields = list(map(int, line.split()))
            require(fields[:3] == [left*mesh, right*mesh, mesh], 'mismatched endpoints')
            auxiliary = Q(fields[-1], SCALE)
            minimum = auxiliary if minimum is None else min(minimum, auxiliary)
            margin = min(primary, auxiliary)
            require(margin > Q(1, 200) and margin*left/right-LOSS > Q(1, 210),
                    f'real count on [{left},{right}]')
            count += 1
        require(minimum == Q(expected, SCALE), 'fixed minimum')
    require(count == 2108, 'finite coverage')
    ray_rows = re.findall(r'\{\[(0\.\d+),(0\.\d+)\]\}&(\d+)&([\d.]+)', source)
    require(len(ray_rows) == 4, 'infinite range table in squares.tex')
    for i in (0, 1):
        log = (PRIMARY/'ray'/f'ray{i}.log').read_text().splitlines()
        if i == 0:
            for raw, (lo, hi, n, cap) in zip(log[1:5], ray_rows):
                require(raw.startswith(f'range {lo} .. {hi}: {n} cells,'),
                        'printed quadrature partition')
                require(Q(float.fromhex(raw.split('cap ')[1].split()[0])) < Q(cap),
                        'printed quadrature cap')
        line = log[-2]
        diff = Q(float.fromhex(line.split('diff=')[1].split()[0]))
        require(diff-DEBITS > Q('.0065') and diff-DEBITS-LOSS > Q(1, 210), 'ray cost')
    fields = list(map(int, re.findall(r'\d+', (fixed/'logs'/'ray-fixed.txt').read_text().splitlines()[-2])))
    require(fields[0] == SCALE and fields[1]-fields[2] == fields[3] == 1793475284836,
            'fixed ray summary')
    diff = Q(fields[3], SCALE)-DEBITS
    require(diff > Q('.00635') and diff-LOSS > Q(1, 210), 'fixed ray margin')
    print(f'Confirmed both count bounds on {count} closed panels and the full half-line.',
          flush=True)


def check_records():
    run(*PYTHON, 'replay.py', '--records', cwd=PRIMARY)
    run(*PYTHON, 'exact_rows.py', cwd=PRIMARY/'certificate',
        expected=PRIMARY/'certificate'/'logs'/'exact-rows.log')
    run(*PYTHON, 'half_intervals.py', cwd=REAL, expected=REAL/'halves.log')
    run(*PYTHON, 'audit.py', cwd=REAL/'independent')
    run(*PYTHON, 'audit.py', cwd=REAL/'overlap')
    run(*PYTHON, FIXED_CHECK, '--logs')
    check_real_count(FIXED)


def cpp_witnesses(work):
    for src, log in [('halves.cpp', 'direct-half.log'),
                     ('independent/independent.cpp', 'independent/independent.log'),
                     ('overlap/overlaps.cpp', 'overlap/overlaps.log')]:
        exe = work/Path(src).stem
        run(os.environ.get('CXX', 'c++'), '-O3', '-std=c++17', REAL/src, '-o', exe, cwd=work)
        run(exe, cwd=work, expected=REAL/log)


def full():
    with tempfile.TemporaryDirectory(prefix='squares-') as tmp:
        work = Path(tmp)
        cpp_witnesses(work)
        # The primary replay copies only sources to its own temporary tree.
        run(*PYTHON, 'replay.py', cwd=PRIMARY)
        data = work/'integer-audit'
        data.mkdir()
        for file in FIXED.iterdir():
            if file.is_file() and file.suffix in {'.cpp', '.hpp', '.sh', '.py'}:
                shutil.copy2(file, data/file.name)
        run('sh', 'reproduce.sh', cwd=data)
        run(*PYTHON, FIXED_CHECK, '--data', data, '--logs')
        check_real_count(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--records', action='store_true',
                      help='Repeat the Python witness searches and audit archived bounds only.')
    mode.add_argument('--cpp-witnesses', action='store_true',
                      help='Repeat just the three C++ half-interval and overlap searches.')
    args = parser.parse_args()
    integrity()
    if args.cpp_witnesses:
        with tempfile.TemporaryDirectory(prefix='squares-') as tmp:
            cpp_witnesses(Path(tmp))
        print('PASS - fresh C++ witness and overlap searches')
        return
    check_records()
    if not args.records:
        full()
    print('PASS - ' + ('stored bounds and fresh Python witnesses' if args.records else
                       'fresh witnesses and both numerical certificates'))


if __name__ == '__main__':
    main()

