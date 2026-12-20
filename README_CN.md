# Auto Mathematics · 自动数学研究

[English](README.md)

这里收录四项解析数论研究。前两项附 Lean 4 形式化证明，后两项附数学论文和可复现的数值验算。

| 结果 | 论文 | Lean 4 | 数值验算 |
| --- | --- | --- | --- |
| [实数平方区间内的二殆素数](RealSquares/README_CN.md) | [PDF](RealSquares/paper/squares.pdf) · [TeX](RealSquares/paper/squares.tex) | [Ptwo.lean](RealSquares/Ptwo.lean) | [复现方法](RealSquares/paper/README_CN.md) |
| [平方根长度区间的素数上界](SquareRoot/README_CN.md) | [PDF](SquareRoot/paper/sieve.pdf) · [TeX](SquareRoot/paper/sieve.tex) | [SqrtBound.lean](SquareRoot/SqrtBound.lean) | [复现方法](SquareRoot/paper/README_CN.md) |
| [零点算术相位抵消与素数间隙](ZeroPhases/README_CN.md) | [PDF](ZeroPhases/gaps.pdf) · [TeX](ZeroPhases/gaps.tex) | 暂未形式化 | [复现方法](ZeroPhases/README_CN.md) |
| [一般短区间内的二殆素数 · 指数 0.4345](ShortP2/README_CN.md) | [PDF](ShortP2/short-p2.pdf) · [TeX](ShortP2/short-p2.tex) | 暂未形式化 | [复现方法](ShortP2/README_CN.md) |

## 四项结果

**二殆素数。** 对每个实数 $x\ge 1$，都存在整数 $m$ 满足

$$
x^2 < m < (x+1)^2,\qquad \Omega(m)\le 2.
$$

$\Omega$ 按重数计算素因子个数，因此素数的平方也符合条件。记满足条件的整数个数为 $N_2(x)$。当 $\log(x+1)\ge 14$ 时，有

$$
N_2(x)>\frac{x+1/2}{210\log(x+1)}.
$$

**素数上界。** 当实数 $z$ 趋于无穷时，素数计数函数满足

$$
\limsup_{z\to\infty}\frac{(\pi(z+\sqrt z)-\pi(z))\log z}{\sqrt z}\le 3.
$$

这是渐近上界。前一项二殆素数定理则从底数 1 起覆盖全部实数。

**零点算术相位抵消与素数间隙。** 在狄利克雷 $L$ 函数的广义黎曼假设（Dirichlet GRH）下，当 $T\to\infty$、$X\ge T^2$ 且 $X=T^{2+o(1)}$ 时，论文中零点相位平均值的模至多为 $0.935043+o(1)$。结合上面的平方根长度区间上界，得到相邻素数间隙的渐近估计

$$
\limsup_{n\to\infty}\frac{p_{n+1}-p_n}{\sqrt{p_n}\log p_n}<0.772481.
$$

**一般短区间的二殆素数。** 对每个充分大的实数 $X$，令 $H=X^{0.4345}$。严格开区间 $(X,X+H)$ 内满足 $\Omega(m)\le 2$ 的整数个数至少为 $cH/\log X$，其中 $c>0$ 与 $X$ 无关，素因子按重数计。这个无条件渐近结果没有给出具体起点，与第一项的全范围结论相互独立。

## 自动研究策略

[P₂ 研究提示词](prompt.txt) 分别列出后来提出的实数目标和最初整数问题的英文原文。平方根长度区间上界是研究过程中得到的另一项独立成果。

1. **先明确量词。** 一个见证整数 $m$ 恰好能覆盖 $\sqrt m-1 < x < \sqrt m$。只验整数底数会遗漏可能的空隙。我们把小范围化成区间覆盖问题，逐一检查相邻区间严格重叠。
2. **先估算收益，再扩大计算。** 对不同筛法，先估算参数达到理想值时能省下多少误差。二殆素数证明利用素因子的顺序约束 Selberg 筛权，选择筛权时使用的二次型也能控制双线性余项。
3. **把实验变成不等式。** 先数值搜索候选筛权和截点，再对每个闭区间连同端点作严格估计，最后用解析方法覆盖无穷尾段。论文目录中的程序可复算有限部分。
4. **独立检验推理。** 分别质疑极限、常数和文献输入，再用 Lean 检查推导。形式化过程中有些有限计算换用了等价证明，详见[二殆素数对照](RealSquares/notes/map.md)和[素数上界对照](SquareRoot/notes/map.md)。

## 形式化范围

前两项工程均按项目约定的 **L2** 标准，从明确列出的既有文献命题推出结论。[二殆素数的五项输入](RealSquares/DEPENDENCIES.md)和[素数上界的四项输入](SquareRoot/DEPENDENCIES.md)仍作为参数。两项证明均不假设 RH 或 GRH。论文数值验算可以独立于 Lean 运行。

## 构建两个 Lean 工程

安装 Git、Python 3.10 以上版本和 [elan](https://github.com/leanprover/elan)。每个工程分别锁定 Lean 4.34.0-rc2 和 Lake 依赖。在仓库根目录运行以下命令。

~~~sh
for project in SquareRoot RealSquares; do
  (
    set -e
    cd "$project"
    lake exe cache get
    python3 -E -B verify.py
  ) || exit 1
done
~~~

验证程序依次构建工程、在 Lean 内核中重放声明并检查公理依赖。首次运行需要下载依赖。CPU 数值复算见[二殆素数指南](RealSquares/paper/README_CN.md)和[素数上界指南](SquareRoot/paper/README_CN.md)。

第三项工作的数值检查只需 Python 3.10 以上版本。在仓库根目录运行以下命令。

~~~sh
python3 -E -B ZeroPhases/check.py --sieve SquareRoot/paper/sieve.tex
~~~

第四项的完整数值复算还需支持 128 位整数和定向舍入的 C++17 编译器。详见[短区间复现指南](ShortP2/README_CN.md)。

~~~sh
python3 -E -B ShortP2/check.py
~~~
