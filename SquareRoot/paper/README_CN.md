# 平方根长度区间的素数上界 · 数值验算

[English](README.md)

[PDF](sieve.pdf) · [LaTeX](sieve.tex) · [Lean](../README_CN.md)

在本目录使用 CPU 运行。

~~~sh
python3 -E -B check.py
python3 -E -B check.py --pdf
~~~

第一条命令用 Python 3.10 以上版本检查源文件、以有理数运算枚举指数区域并验证计数恒等式。第二条还会重新编译 PDF 并逐页比较渲染结果，需要已有缓存的 Tectonic 以及 Poppler 的 pdfinfo 和 pdftoppm。

[指数界](verify_level.py) · [结构检查](verify_structure.py)
