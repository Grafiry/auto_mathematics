# 平方根长度区间的素数上界

[English](README.md)

[论文](paper/sieve.pdf) · [证明对照](notes/map.md) · [文献输入](DEPENDENCIES.md) · [数值验算](paper/README_CN.md)

对实数 $z$，素数计数的渐近上界为

$$
\limsup_{z\to\infty}\frac{(\pi(z+\sqrt z)-\pi(z))\log z}{\sqrt z}\le 3.
$$

区间左开右闭。对每个 $\varepsilon>0$，归一化计数在充分大时至多为 $3+\varepsilon$。证明使用四项显式文献输入，没有给出数值起点。 精确声明见 [`RootSieve.square_root_interval`](SqrtBound.lean)。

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
