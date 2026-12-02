# 正弦权窗给出的 Sidon–Ramsey 二阶上界

若长度为 $n$ 的连续整数区间可以用 $k$ 个 Sidon 集覆盖成分划，则在 $k\to\infty$ 时

$$
 n\le k^2+\frac{\pi}{2\sqrt2}k^{3/2}
          +\frac{\pi^2}{16}k+O(\sqrt{k}).
$$

因此第一个无法分划的长度 $\mathrm{SR}(k)$ 也满足同样的上界，最后加一并入余项。

## 有限区间不等式

取 $m$ 个平移 $0,\ldots,m-1$ 和非负权 $w_0,\ldots,w_{m-1}$，归一化使权和为 1，记
$$
 Q=\sum_i w_i^2,\qquad D=\sum_{i,j}w_iw_j|i-j|.
$$
有限定理对非负整数权给出
$$
 \sum_{i,j}w_iw_j(n-|i-j|)_+
 \le k\sum_{i,j}w_iw_j
       \begin{cases}n,&i=j,\\k,&i\ne j.\end{cases}
$$
两边对权都是二次齐次多项式。清除分母可得非负有理权版本，对有限维权向量逐项取极限可得非负实权版本。由 $(n-|i-j|)_+\ge n-|i-j|$，有 $n-D\le k^2+k(n-k)Q$。因此只要 $kQ<1$，
$$
 n\le k^2+\frac{(k^3-k^2)Q+D}{1-kQ}. \tag{1}
$$

## 连续权与离散误差

令 $f(x)=(\pi/2)\sin(\pi x)$ 定义在 $[0,1]$ 上，按单元格积分取权
$$
 w_i=\int_{i/m}^{(i+1)/m} f(x)\,dx \quad(0\le i<m).
$$
令 $B=\int_0^1 f^2=\pi^2/8$，并取独立同分布且密度为 $f$ 的 $X,Y$。分布函数为 $F(x)=(1-\cos(\pi x))/2$。对每个 $x$，两点落在 $x$ 的两侧有概率 $2F(x)(1-F(x))$。积分得到
$$
 A=\mathbb E|X-Y|=2\int_0^1 F(x)(1-F(x))\,dx=\tfrac14.
$$

把 $m w_i$ 看成第 $i$ 个单元格上的平均密度，并记分段常数函数为 $f_m$。每个单元格上 $f-f_m$ 的积分为零，故
$$
 0\le B-mQ=\int_0^1(f-f_m)^2
     \le \frac{\|f'\|_\infty^2}{m^2}.
$$
于是 $Q=B/m+O(m^{-3})$，其隐常数与 $k,m$ 无关。令 $I=\lfloor mX\rfloor,J=\lfloor mY\rfloor$，忽略概率为零的端点。因 $\bigl||I-J|-m|X-Y|\bigr|\le1$，有 $D=mA+O(1)$，且误差绝对值至多 1。

## 窗宽选择及展开

取 $m$ 为最接近 $t k^{3/2}$ 的正整数。只要 $t>0$ 固定，
$$
 Q=(B/t)k^{-3/2}+O(k^{-3}),\qquad
 D=At\,k^{3/2}+O(1).
$$
此时 $kQ\to0$。式 (1) 分子为
$$
 (At+B/t)k^{3/2}-(B/t)k^{1/2}+O(1),
$$
倒数因子为
$$
 (1-kQ)^{-1}=1+(B/t)k^{-1/2}+O(k^{-1}).
$$
取 $t=\sqrt{B/A}=\pi/\sqrt2$ 使 $At+B/t=2\sqrt{AB}$ 取最小值。乘开上两式即得
$$
 n\le k^2+2\sqrt{AB}\,k^{3/2}+2AB\,k+O(\sqrt{k}).
$$
其中 $AB=\pi^2/32$，从而得到开头的两个常数。

## 正弦权在固定连续密度中的地位

对任意固定概率密度 $f\in L^2[0,1]$，仍记 $F(x)=\int_0^xf$，$B=\int f^2$，$A=2\int F(1-F)$。Cauchy–Schwarz 和绝对连续函数的换元公式给出
$$
 AB\ge 2\left(\int_0^1 f(x)\sqrt{F(x)(1-F(x))}\,dx\right)^2
     =2\left(\int_0^1\sqrt{u(1-u)}\,du\right)^2
     =\frac{\pi^2}{32}.
$$
正弦密度满足 $f=\pi\sqrt{F(1-F)}$，使这个下界取等号。因此只考虑固定连续密度的单元格权、且优化 $t$ 时，上述推导中的 $k^{3/2}$ 系数已最小化。
