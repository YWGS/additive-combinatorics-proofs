# A limit of the weighted-window test for Sidon partitions

For each of the five color counts below, the listed bound is the strongest possible within the following test. Choose one consecutive window of width $1\le m\le n$, arbitrary nonnegative integer weights inside it, and use the exact integer balancing correction at every site. Compare the resulting lower bound on weighted same-color overlaps with the upper bound obtained by allowing each color at most one pair per nonzero difference.

| Colors $k$ | Upper bound attained | Last length the test cannot exclude $n$ |
|---:|---:|---:|
| 13 | 228 | 227 |
| 14 | 262 | 261 |
| 15 | 298 | 297 |
| 17 | 376 | 375 |
| 20 | 510 | 509 |

The positive certificates use parabolic weights. Their numerical inequalities are checked in [WeightedNumerics.lean](WeightedNumerics.lean). The argument below excludes all integer weights at the preceding lengths, with [check_window_limit.py](check_window_limit.py) supplying the finite calculation.

## The exact contradiction margin

Use shifts $i=0,\ldots,m-1$ of an $n$-point interval. Write $w_i\ge0$ for the weight of shift $i$, $S=\sum_iw_i$, and $Q=\sum_iw_i^2$. A point covered with total mass $s$ has integer masses $b_1,\ldots,b_k$ in the color classes. If $r=s\bmod k$, balancing the $b_i$ gives

$$
k\sum_c b_c^2\ \ge\ s^2+G(s),
\qquad G(s)=r(k-r).
$$

At each shift pair $i,j$, the intersection of the two shifted intervals has size $n-|i-j|$, since $m\le n$. The same-color overlap is at most $k$ for distinct shifts and equals $n$ for equal shifts. Thus the test excludes length $n$ precisely when

$$
F=\sum_{i,j} w_iw_j(n-|i-j|)+\sum_zG(s_z)
      -k\sum_{i,j}w_iw_j\bigl(n\,\mathbf1_{i=j}+k\,\mathbf1_{i\ne j}\bigr)>0.
$$

Here $s_z=\sum_{i:\ i\le z<i+n}w_i$. Write $u_j=\sum_{0\le i<j}w_i$ for $0\le j\le m$, so $u_0=0$ and $u_m=S$. Each cut between two shifts contributes its left mass times its right mass in both orientations. Hence

$$
D=\sum_{i,j}w_iw_j|i-j|=2\sum_{j=1}^{m-1}u_j(S-u_j).
$$

The sequence of site masses consists of the $m-1$ internal prefixes, $n-m+1$ copies of $S$, and the $m-1$ complementary suffixes. Set $A=k(n-k)$ and define
$$
P_S(u)=2u(S-u)-G(u)-G(S-u)+G(S).
$$
Substituting the two identities gives
$$
F=(n-k^2)S^2+nG(S)-A Q-\sum_{j=1}^{m-1}P_S(u_j). \tag{1}
$$

**Zero weights.** For nonnegative integers $u,v$ with residues $r,t$ modulo $k$, the difference $G(u)+G(v)-G(u+v)$ equals $2rt$ if $r+t\le k$, and $2(k-r)(k-t)$ otherwise. In both cases it is at most $2uv$. Thus $P_S(u)\ge0$, including $P_S(0)=P_S(S)=0$. Removing a zero weight removes a repeated prefix without changing $Q$, $S$, or any remaining prefix. Formula (1) shows that this can only increase the gap. The all-zero window has gap zero.

**Shorter intervals.** For fixed weights and $n\ge m$, equation (1) has the form
$$
F(n)=n\bigl(S^2-kQ+G(S)\bigr)
       -\Bigl[k^2(S^2-Q)+\sum_{j=1}^{m-1}P_S(u_j)\Bigr].
$$
The bracket is nonnegative. A positive gap therefore requires a positive slope, and remains positive for all larger $n$. Ruling out positive gaps in the last column of the table also rules them out for every smaller length admitting the same window.

## Analytic bound for total weight at least 376

Linearly interpolate the prefixes on the interval $[0,m]$, writing $p(j)=u_j$. On a unit interval with endpoint masses $u,v$, direct integration gives
$$
\int 2p(S-p)\,dt=u(S-u)+v(S-v)+(v-u)^2/3.
$$
The endpoint masses $0,S$ contribute zero when these integrals are summed. Since $p'=w_i\ge0$ on step $i$, the arithmetic–geometric mean inequality gives
$$
\begin{aligned}
A Q +D
  &= \int_0^m\!\bigl((A-\tfrac13)(p')^2+2p(S-p)\bigr)\,dt\\
  &\ge 2\sqrt{2(A-\tfrac13)}
           \int_0^S\!\sqrt{x(S-x)}\,dx
   =\pi\sqrt{(A-\tfrac13)/8}\,S^2.
\end{aligned}
$$
Here $A>1/3$ for all five cases. The last integral is a semicircle area. There are $n+m-1\le 2n-1$ sites and $G(s)\le k^2/4$. Consequently
$$
F\le \Bigl(n-k^2-\pi\sqrt{(A-\tfrac13)/8}\Bigr)S^2+nk^2/2.
$$

At each entry of the table the following strict comparison holds in rational arithmetic with $p_0=314159/100000<\pi$:
$$
\frac{p_0^2(A-1/3)}8>
\left(n-k^2+\frac{nk^2}{2\cdot376^2}\right)^2.
$$
The term in parentheses is positive. It follows that $F<0$ for all $S\ge376$. The checker also certifies the numerical lower bound on $\pi$ using Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$, the first four alternating terms for $\arctan(1/5)$, and $\arctan(1/239)<1/239$.

## Exact check for total weights 1 through 375

With zero weights removed, an integer window is a strictly increasing path of prefix masses from 0 to $S$. The jump $u\to v$ costs $A(v-u)^2$, and every internal node $v$ costs $P_S(v)$. Equation (1) makes the largest possible gap equal to $(n-k^2)S^2+nG(S)$ minus the least path cost when there is no width restriction. This relaxation gives an upper bound on the gap attainable with $m\le n$. The shortest path can be computed with integers only:
$$
d(0)=0,\qquad
d(v)=\min_{0\le u<v}\bigl(d(u)+A(v-u)^2\bigr)
                  +\mathbf1_{v<S}P_S(v),\qquad 1\le v\le S.
$$

Across all 375 positive masses the maximum relaxed gap is exactly zero for every one of the five cases. Weight one in a window of width one attains equality.
