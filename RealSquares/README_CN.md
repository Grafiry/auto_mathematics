# 实数平方区间内的二殆素数

[English](README.md)

[论文](paper/squares.pdf) · [证明对照](notes/map.md) · [文献输入](DEPENDENCIES.md) · [数值验算](paper/README_CN.md)

对每个实数 $x\ge 1$，都存在整数 $m$ 满足

$$
x^2 < m < (x+1)^2,\qquad \Omega(m)\le 2.
$$

素因子按重数计算。同一文件还给出整数底数情形和 $\log(x+1)\ge14$ 时的严格计数下界。证明使用五项显式文献输入。 精确声明见 [`Ptwo.real_squares`](Ptwo.lean)。

## 构建和检查

安装 Git、elan 和 Python 3.10 以上版本后，在本目录执行第一组命令。第二组命令可以查看定理签名并再次执行内核重放。

~~~sh
lake exe cache get
python3 -E -B verify.py
~~~

~~~sh
./run test/accept.lean
./run --replay
~~~

[返回自动研究策略](../README_CN.md#自动研究策略)
