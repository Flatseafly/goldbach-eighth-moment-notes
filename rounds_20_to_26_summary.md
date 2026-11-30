# Goldbach 多项式八阶矩支撑（Rounds 20–26 + Atlas 3 阶段整理）

> **目标问题**：[L-goldbach-polynomial-eighth-moment-support](https://www.google.com/search?q=https://www.movan.tech/goldbach/api/task%3Flemma%3DL-goldbach-polynomial-eighth-moment-support)（当前线上分值 **824 分**）及其第 8 层残差叶节点 [L-goldbach-cut-5b31165ddb202c44682a5942](https://www.google.com/search?q=https://www.movan.tech/goldbach/api/task%3Flemma%3DL-goldbach-cut-5b31165ddb202c44682a5942)（当前 **438 分**）。
>
> **文献溯源**：[PR #4189](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4189) 确认该母题对应 Althöfer–Chen–Perelli–Pintz ([arXiv:2611.09386v1](https://arxiv.org/html/2611.09386v1)) Theorem F / 式 (4.6) 的支撑基数损失界；上游仓库 [CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) 中已合入的 `CubicShortIntervalRigidity.lean`、`CubicFixedLinearDefect.lean`、`FactorBoxDeterminantEnergy.lean`、`ReciprocalChordSum.lean` 均针对 3-vs-3 六阶矩或线性切片，一般 4-vs-4 八阶矩（$0 < \varepsilon \le 1/2$）在开源社区仍未解决（见 Discussions [#5542](https://www.google.com/search?q=https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5542)、[#5737](https://www.google.com/search?q=https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5737)、[#6663](https://www.google.com/search?q=https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6663)）。

## 一、临界尺度与双向归约主线

在临界尺度 $M \asymp N^2$，$Q \asymp N^{1/3}$，$m = \max_j \vert{}A_j\vert{} \asymp N^{2/3}$，$S \asymp Qm^2 \asymp N^{5/3}$，块严格有序 $A_1 < \cdots < A_Q \subseteq [1, M]$ 下，定义公共小倍增集 $X$（$\vert{}X\vert{} \le S,\, \vert{}X-X\vert{} \le H\vert{}X\vert{}$）的端点捕获量：

$$
I_A(X) = \sum_{j=1}^Q \max_{z_j \in \mathbb Z} \#\{x \in A_j : x^3 \in z_j + X\}.
$$


由 Reiher–Schoen 定量 BSG 定理，若对所有小倍增集 $X$ 有 $I_A(X) \ll_\varepsilon M^\varepsilon H^b N^{1-\gamma}$（$\gamma > 0$），则全局弦能量满足 $\mathcal E(r) \ll_\varepsilon M^\varepsilon N^{5-\delta}$，其中 $\delta = \frac{\gamma}{2(4b + 5/6)}$。

## 二、已无条件证毕的核心定理（Rounds 20–26）

1. **平衡二维整数盒全生成元捕获定理（Round 21 定理 1）**：

   * 对所有 $l, k \ll N^{5/6}$、**所有** $B \ge l$（彻底封死 Round 20 遗留的 $B \in [N^{13/3}, N^{29/6}]$ 窗口），利用 5 阶近曲线整数行列式（牛顿差商 + 非零 Wronskian $-\frac{5}{1024} c_0^2 h^{-7}$）与双重跨度预算（$\sum h \le T,\, \sum w \le Qk$），无条件证得：
     

     $$
     I_A([l] + B[k]) \ll_\varepsilon M^\varepsilon N^{71/72}.
     $$

2. **低直径捕获与 Ruzsa 放大定理（Round 22 定理 1 & 2）**：

   * 任意直径 $\operatorname{diam}(Y) \le N^{17/3-\sigma}$ 的子集 $Y \subseteq X$ 满足 $I_A(Y) \ll_\varepsilon M^\varepsilon H^{4/5} N^{1-\sigma/20}$。

   * 若存在固定 $r \ge 1$ 及 $Z \subseteq rX - rX$ 满足 $\vert{}Z\vert{} \ge N^{5/3-\theta}$、$\operatorname{diam}(Z) \le N^{17/3-\sigma}$ 且 $\theta < \sigma / 20$，则 $I_A(X)$ 自动闭环。

3. **不交立方弦原点 AP 界与四阶宽带行列式（Round 22 定理 3 & 4）**：

   * 两两不交根区间 $[y_i, x_i]$ 落在任意步长原点 AP $d[1, L]$ 中的弦数至多 $O_\varepsilon(M^\varepsilon L^{1/2})$；

   * 通过错开双窗口取公共起点消去偏移 $a$，推广到任意偏移仿射 AP（Atlas 2/Round 23 式 A）：$\vert{}D_R \cap (a + d[1,L])\vert{} \ll_\varepsilon N + M^\varepsilon R\sqrt{L}$；

   * 四阶近曲线行列式给出任意宽度 $N^{9/5}$ 区间（以及不交热门短弦 $W$ 上宽度 $N^{1.9}$ 区间）的严格非集中界。

4. **最优秩半径与较低高度层关闭（Atlas 2 / Round 23）**：

   * 取 $R = \lfloor c(V/Q_0) N^{-\xi} \rfloor$：$\xi=0$ 时，所有 $T^2 W_C \ll N^{6-\lambda}$（$\lambda > 0.04$，包含一切 $T \ll N^{2-a},\, a > 1/75$）的高度层**直接无条件关闭**；最高层取 $\xi = 1/1000$ 得 $\vert{}D_R\vert{} \gg_\varepsilon M^{-\varepsilon} N^{5/3-0.003}$，$\operatorname{diam}(D_R) \ll N^{17/3-0.001}$。

5. **富标签净化与三配对剥离（Rounds 23–25）**：

   * 令 $P = N^{0.01}$ 净化四种标签（$h, s, q, x/y$）并清理 $h < N^{5/3-1/50}$；

   * 将 $(X^3-Y^3)-(x^3-y^3)=v$ 按原配对、同侧端点差、二元立方和三种方式重排后，固定 $v \ne 0$ 下的全部零范数分支（$\ll_\varepsilon M^\varepsilon N$）**与**十二类比例高度 $\le J = N^{5/6-0.004}$ 分支（$\ll_\varepsilon M^\varepsilon N^{5/3-0.008}$）均已无条件压过门槛。

6. **固定热门平移的仿射除数定理（Round 25 定理 1 & 2）**：

   * 对固定 $v \ne 0$，任意仿射关系 $bk - ah = e$ 推出整除式 $k \mid (ax)^3 - (ax+e)^3 + a^3 v$，每条仿射线仅承载 $O_\varepsilon(M^\varepsilon N)$ 个解，从而无条件关闭宽 $N^{2/3-0.008}$ 的仿射缺陷带与近中心命中 $\vert{}s_d - s_{d+v}\vert{} \le T N^{-51/50}$。

7. **局部—全局能量严格双向等价（Round 25 定理 4）**：

   * 存在 $\delta_0 > 0$ 使 $\mathcal E(r) \ll_\varepsilon M^\varepsilon N^{5-\delta_0}$，与存在 $\eta > 0, \rho > 3\eta$ 使截断近邻立方弦集 $D_\eta$ 满足 $E(D_\eta) \ll_\varepsilon M^\varepsilon \vert{}D_\eta\vert{}^3 N^{-\rho}$（例如 $\eta=0.001,\, \rho=0.004$）**严格双向等价**。

8. **六变量短弦平均归约与条件纤维平方筛（Atlas 3 + Round 26）**：

   * 将 $E(D_\eta)$ 按 $(x, B_{\mathrm{left}})$（小块大小 $s=\lceil N^{0.01}\rceil$）分组，无条件归约为证明 $T_s = \sum_{(z,z')\in\mathcal P_s} R_D(z'^3-z^3) \ll_\varepsilon M^\varepsilon n N s\, N^{-0.009}$；

   * 平方筛（$P = N^{0.02}$）已无条件剥离对角项（$N^{-0.02}$）、大条件纤维（$N^{-0.01}$）、偏置坏素数（$N^{-0.01}$），并建立保留真实 $A$ 端点的双素数筛恒等式（误差 $N^{-0.03}$）；

   * 六元混合能量界 $T(D,W) \le n^{5/4} E(W)^{1/4}$ 与端点秩距分析无条件清除了五类近接/低支持分支（节省 $0.0100\sim 0.0180$）。

## 三、已用严格反例彻底排除的死胡同

| 已否证路线 | 核心反例 / 障碍 | 
| ----- | ----- | 
| 单模 $p \asymp N^{5/3}$ + 标签度数 | $p \equiv 2\pmod 3$ 模型：模碰撞 $\gg N^5$ vs 整数碰撞 $O_\varepsilon(N^{2+\varepsilon})$ | 
| 任意小倍增集含于单个低秩多项式体积 GAP | $X_r = [0, L-1] + L\{0,1,R,\dots,R^{r-1}\}$ 迫使 $d \ge r/2 - O_b(1)$ | 
| 局部差集 $(X-X)$ 的少量 2D Box + 短区间覆盖 | 三层盒 $X_3 = [n] + R[n] + R^2[n]$（$H=8$）需 $\gg N^{5/9}$ 个 2D Box（但直接由低直径定理 1 得 $N^{17/18}$） | 
| 无 $t_j=x_j^3$ 的纯三维十二阶矩 $\to$ 横向复制 | Sidon 集 $t_j = 2Nj+(j^2\bmod N)$ 耦合随机 $(x_j,x_j^2)$ 满足 $\int_{\mathbb T^3}\vert{}G\vert{}^{12}\ll M^\varepsilon N^6$ 但无横向复制 | 
| 未净化的短间隙二阶矩 $\sum \nu_R(v)^2$ | 三根群 $C_{\mathrm{lo}}, C_{\mathrm{hi}}, C_{\mathrm{sp}}$ 利用 $8d(6u)^2=18d(4u)^2$ 产生 $v_d=1330d^3$，重数达 $\gg N$（但 $H\ge N^{0.2497}$ 且 $G_R\gg NR$） | 
| 仅凭根链图 + 四标签净化 + AP/Box 排除推导热门平移上界 | 非立方模型 $b_j = 1 + B^2 j + B w_j + u_j$ 满足全部图/净化/非集中条件且有 $>N$ 个热门平移 | 
| 仅凭不交短根区间推导低标签复杂度 | 真实立方序列 $g_j = g_0 + j$ 给出 $L_h=L_s=L_q=L_\lambda\asymp N^{0.982}$（但 $\vert{}2W\vert{}\asymp K^2$） | 

## 四、沙盒 C++ 数值实验汇总（`g++ -O3`, `__int128_t`）

| 探针程序 | 检验内容 | 核心实测发现 | 
| ----- | ----- | ----- | 
| `dr_gap_probe.cpp` | $N\le 216$ 上 $G_R$、$\sum\nu_{\mathrm{hard}}^2$、可控占比 `ctrl%` 与 SA 对抗 | `Random` 可控占比降至 `1.2%`；但即使 `SA_MinG` / `SA_MaxHard2` 下 $G_R$ 指数仍达 `1.444`，`hard2/tgt` 单调跌至 `0.101` | 
| `dr_min2d_probe.cpp` | SA 对抗最小化 $\Vert{}2D_R\Vert{}/\Vert{}D_R\Vert{}$（$N\le 125$） | 即使直接压低倍增，$\Vert{}2D_R\Vert{}$ 仍占 $\binom{n+1}{2}$ 的 `93.6%～96.1%` | 
| `multiprime_probe.cpp` | 阿特拉斯单模反例上双素数 $(p_1, p_2)$ 分散效应 | $N=125$ 时 `1-mod` 为 $2.08\times 10^8$（$N$-exp `3.967`），耦合 $p_2\asymp N^{5/3}$ 后骤降至 $4.31\times 10^4$（`2.210`） | 
| `rdv_probe.cpp` | 热门窗口 $[1, U/g]$ 内 $\max R_D(v)$ 与 `SA_MaxRDv` | $N\le 216$ 下 $\max R_D(v)$ 仅约 $N^{0.54\sim 0.656}$（`RDv/n = 0.0119`），`SA_MaxRDv` 无法超过随机基线 | 
| `hot_shift_structure_probe.cpp` | $\Gamma_{\mathrm{greedy}}(D_R)$ 与前 $g$ 个热门平移质量比 | $\Gamma_{\mathrm{greedy}}$ 达 $n$ 的 `95%+`（指数 `1.473`）；`top_g_mass / (n^2/g)` 从 `0.1381` 跌至 `0.0234` | 
| `eq55_and_energy_probe.cpp` | 接口 I 的 $E(D_R)/n^3$（含 `SA_MaxE`）与接口 II 过滤 | $E(D_R)/n^2$ 始终钉在 `2.29～2.41`（$E/n^3$ 按 $O(1/n)$ 跌）；`survR25` 在 $N\le 125$ 全为 `0` | 
| `square_sieve_ts_probe.cpp` | $T_s/(nNs)$ 与素数对平方筛消去（$N\le 125$） | $T_s/(nNs)$ 从 `0.0323` 跌至 `0.0101`；$N=64$ 时平方筛非平方项抵消至 `1.46%～1.72%` | 
| `thin_fiber_probe.cpp` | 薄条件纤维占比、跨纤维消去 `thinCancel` 与平方类集中 | `Random` 薄纤维占比达 `63.2%`，但跨组求和后 `thinCancel = 0.0397`（96% 消去）；最大平方类仅为 `c=1`（`4.10%`） | 

## 五、当前最窄的待破局靶心（Round 27）

1. **主攻 A（跨薄条件纤维的平方筛消去）**：禁止逐 $(k,r)$ 切片后取绝对值，利用 $\gcd(k, pq) = 1$ 把 $d+w = km$ 解耦并跨全部薄纤维求和，证出 $N^{-0.009}$ 消去（见 [Ruzsa–Shakan–Solymosi–Szemerédi, arXiv:1910.02159](https://arxiv.org/abs/1910.02159) 与 [McGrath, arXiv:2207.03595](https://arxiv.org/abs/2207.03595) 的多项式筛对比）。

2. **主攻 B（不交热门短弦的二重和集增长）**：对反设提取出的 $K \gg M^{-\varepsilon} N^{0.982}$ 个不交热门短根区间 $W \subseteq D - D$（$\operatorname{diam}(W) \ll N^{5.018}$），证明 $\vert{}2W\vert{} \gg_\varepsilon M^{-\varepsilon} N^{1.644}$（等价地 $E(W) \ll_\varepsilon M^\varepsilon K^{2.32}$）即可直接由 Round 22 Ruzsa 放大定理闭合全局。