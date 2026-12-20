# 一般短区间内的二殆素数 · 指数 0.4345

[English](README.md) · [论文 PDF](short-p2.pdf) · [LaTeX](short-p2.tex) · [返回总览](../README_CN.md)

**Lean 4 暂未形式化。** 本文给出无条件渐近结论，无需黎曼假设。

## 定理

记 $N_2(X,H)$ 为严格开区间 $(X,X+H)$ 内满足 $\Omega(m)\le 2$ 的整数个数。素因子按重数计，因此素数的平方也符合条件。对每个充分大的实数 $X$，有

$$
N_2(X,H)\gg \frac{H}{\log X},\qquad H=X^{0.4345}.
$$

即存在与 $X$ 无关的常数 $c>0$ 和 $X_0$，使得所有 $X\ge X_0$ 都有 $N_2(X,H)\ge cH/\log X$。论文没有给出 $X_0$ 的具体值。

## 与其他结果的关系

[Iwaniec 与 Laborde](https://doi.org/10.5802/aif.848) 给出的指数为 $9/20$，[Jie Wu](https://doi.org/10.1007/s11425-010-4039-y) 给出的指数为 $101/232=0.4353448\ldots$。本文将指数降至 $0.4345$，并给出上述计数下界。第一节说明了向后区间和向前区间的比较方式。

[实数平方区间定理](../RealSquares/README_CN.md) 从底数 1 起覆盖全范围。本文研究更短的区间，两项结果独立。

## 复算

在本目录运行以下命令。需要 Python 3.10 以上版本和支持 128 位整数、双精度定向舍入的 C++17 编译器。可通过环境变量 CXX 指定编译器。

~~~sh
python3 -E -B check.py
~~~

- [check.py](check.py) 核对文件摘要、定理文字、引用和标签，在临时目录编译数值程序，并依次运行两组交叉检验。
- [cert.cpp](cert.cpp) 对积分作严格估计。[arithmetic.py](arithmetic.py) 使用有理数复算最终比较。主项下界与扣除项上界的差为 $36666550689/10^{14}>0.00036$。
- [分区检验](verification/panels/)与[积分检验](verification/integrals/)提供两组独立程序。配套的 log 文件是检查器逐项比对的预期数值输出。

仅运行主计算可用命令 python3 -E -B check.py --primary-only。这些检查覆盖论文的有限数值不等式，渐近推导见正文。全程使用 CPU，无需网络、素数表或零点数据。用 tectonic -X compile short-p2.tex 可以重建 PDF。
