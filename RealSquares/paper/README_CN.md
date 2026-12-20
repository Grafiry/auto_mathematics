# 实数平方区间内的二殆素数 · 数值验算

[English](README.md)

[PDF](squares.pdf) · [LaTeX](squares.tex) · [Lean](../README_CN.md)

在本目录使用 CPU 运行。

~~~sh
python3 -E -B check.py --records
python3 -E -B check.py --cpp-witnesses
python3 -E -B check.py
~~~

第一条命令用 Python 3.10 以上版本搜索小区间的见证，并复核两套已存数值界，覆盖 2,108 个闭区间和无穷尾段。第二条命令重新运行三种 C++ 见证搜索。第三条执行完整计算，在临时目录重新生成两套数值证书，需要 POSIX shell、支持 128 位整数和定向舍入的 C++17 编译器、MPFR、GMP 和 pkg-config。

[主计算](support/result/) · [半区间与重叠检查](support/real-extension/) · [定点计算](support/coordinator/integer-audit/)
