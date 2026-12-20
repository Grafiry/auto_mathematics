# 零点算术相位抵消与素数间隙

[English](README.md) · [论文 PDF](gaps.pdf) · [LaTeX](gaps.tex) · [返回总览](../README_CN.md)

**Lean 4 暂未形式化。** 两条相位定理和素数间隙推论均以 Dirichlet GRH 为前提，包含黎曼 ζ 函数的 RH。本文没有给出数值起点。

## 零点的相位

设 $\gamma$ 为非平凡零点的正虚部，按重数计。定理 1 对每个固定的 $0\le\tau<1/2$，在整个 $T^2\le X\le T^{2+\tau}$ 范围内给出一致的相位抵消。定理 2 在 $X\ge T^2$ 且 $X=T^{2+o(1)}$ 时给出更强的估计

$$
\left|\frac{\sum_{\gamma>0}w(\gamma/(2\pi T))X^{i\gamma}}
{\sum_{\gamma>0}w(\gamma/(2\pi T))}\right|\le 0.935043+o(1).
$$

权函数 $w$ 可以是正半轴上固定的非负光滑紧支撑函数，且积分为正。也可以直接取区间 $[1,2]$ 的指示函数，对应高度 $[2\pi T,4\pi T]$。

## 相邻素数间隙

令 $p_n$ 为第 $n$ 个素数。第 8 节在式 (22) 引用[平方根长度区间论文](../SquareRoot/paper/sieve.pdf)的无条件定理 1，估计目标区间外的素数。只有间隙推论用到这个额外输入。结论为

$$
\limsup_{n\to\infty}\frac{p_{n+1}-p_n}{\sqrt{p_n}\log p_n}<0.772481.
$$

## 复现

在本目录用 Python 3.10 以上版本运行以下命令。

~~~sh
python3 -E -B check.py --sieve ../SquareRoot/paper/sieve.tex
~~~

程序逐项核对式 (22) 与引用的定理，复算相位常数、积分和最后的有理数不等式。详见[算术说明](verification/NOTES.md)。只需 Python 标准库，无需零点表或 GPU。数值检查的范围限于有限计算，渐近论证见正文。
