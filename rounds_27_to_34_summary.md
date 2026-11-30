# Rounds 27–34 与 Atlas 3–4 研究进展与形式化总结

**目标问题**：$d=3$ 稀疏块结构下的 4-vs-4 局部三次弦能量上界
$$\mathcal{E}(r) = \sum_{z \neq 0} r(z)^4 \ll_\varepsilon M^\varepsilon N^{5-\delta_0} \qquad (\delta_0 > 0),$$
对应任务节点 [`L-goldbach-cut-5b31165ddb202c44682a5942`](https://www.movan.tech/goldbach/api/task?lemma=L-goldbach-cut-5b31165ddb202c44682a5942)（临界尺度 $M \asymp N^2$，$|A|=N$，$Q \asymp N^{1/3}$，$m \asymp N^{2/3}$，$S \asymp N^{5/3}$）。

---

## 一、已无条件证明的核心定理（按轮次）

### 1. Round 27 & Atlas 3–4：无平方大筛与 4D 加法立方体归约
* **高阶 Heath–Brown 无平方大筛**（Round 27）：在 $P=N^2$ 尺度下证明 $\mathscr{S} \ll M^\varepsilon \mathcal{C}_{\mathrm{sq}}^{1/2}$。
* **4D 加法立方体增长定理**（Atlas 4）：若 $\mathcal{E}(r) \gg S^3 N^{-\delta}$，则必有
  $$C_4^{\mathrm{distinct}} \gg_\varepsilon M^{-\varepsilon} S^5 N^{-93\delta/2},$$
  其中 16 个顶点落在互异块中（32 个互异根），满足 11 个独立三次方程 $\mathcal{V}$，且实线性子空间刚性保证 $\dim W \le 4$。

### 2. Rounds 28–32：有理曲线排除、粗条带净化与 2-adic 端点切换
* **全高度有理线与固定次数有理曲线排除**（Round 28）：全高度有理线 $\mathscr{L}_2 \ll M^\varepsilon S^2$；4 顶点完全交 $\mathscr{X}_{\mathbf{c}} \subseteq \mathbb{P}^8$ 正规、典范奇异且非单直纹（non-uniruled），故任意固定次数 $\le D$ 的有理曲线总贡献 $\ll_D S^5 N^{-2/3}$。
* **非有理曲线预算与块跨度净化**（Round 29）：$\mathscr{V}_{\mathbf{c}}^{(8)}$ 不被水平亏格 1 曲线覆盖；局部化 Bombieri–Pila 非有理曲线预算归约为 $N^{73/12-\sigma}$；块跨度净化至 $L_j \ll N^{7/4}, L_j/b_j \le N^{-1/4}, x-y \gg N^{7/12}$（节省 $N^{-1/12}$）。
* **粗条带与 2-adic 净化**（Round 30）：$L \asymp N^{39/20}, J \asymp N^{1/20}$，16 个互异条带间距 $\gg N^{71/40}$，长弦 $h = x-y > N^{122/75}$；高 2-adic 赋值点清除后，$DF \equiv 0 \pmod{L^3} \iff DF = 0$。
* **端点切换与全局 $x^3 \bmod L^2$ 单射性**（Round 31）：定理 24 给出 $r_{L^2}(z) \ll N$；全条带枚举下的额外线性同余界 $C_{4,\mathrm{lin}}(L^2) \ll M^\varepsilon S^5 N^{-7/60}$；配合不平衡 2-adic 端点清除（$\max(\nu_2(x),\nu_2(y)) \le \frac{27}{50}\log_2 N$），得到 $x^3 \bmod L^2$ 在保留集 $A_{\mathrm{ret}}$ 上的全局单射性。
* **短块能量收口**（Round 32）：满足 $b > C\Delta^2$ 的短块子集能量 $\mathcal{E}(r_B) \ll_\varepsilon M^\varepsilon m^5$，证明能量必然集中在真长弦 $\Delta > N^{122/75}$ 区域。

### 3. Rounds 33–34：多素数超平面捕获、非平衡矩平面与三次乘积除数切换
* **定理 34（跨顶点公因子净化）**：在总代价 $O_\varepsilon(M^\varepsilon S^5 N^{-3/800})$ 下可要求 $\gcd(h_\omega, z_{\omega'}) \le N^{1/25}$（$\omega \neq \omega'$）。
* **引理 35 & 定理 36（$7/10$ 超平面捕获与多素数公共因子消去）**：以 $\frac{3}{5}$ 权重取 $(1,1,1,-1)$ 族、$\frac{2}{5}$ 权重取 $(1,1,1,-2)$ 族，确保任意非零布尔顶点权重的 $\ge \frac{7}{10}$ 落到同一自由弦上；利用精确 CRT 清除 $\operatorname{rad}(D_\omega) > N^{3/2}$（省 $N^{-1/25}$）与 $D_\omega > N^{16/5}$（省 $N^{-3/100}$），使独占因子 $e_\omega = z_\omega/D_\omega$ 两两互素且 $\prod_\omega e_\omega \gg N^{2792/75}$。
* **定理 37 & 推论 38（非平衡矩平面行列式）**：利用 [Browning–Heath–Brown](https://pure.royalholloway.ac.uk/) 非平衡 Bombieri–Pila 估计 $(N^{503/300}, N^{1103/300})$，全条带依赖的二次矩曲线分支省 $N^{-137/600}$，四次根差曲线省 $N^{-59/400}$，两侧三阶矩判别式相等分支 $\mathfrak{D}_+ = \mathfrak{D}_-$ 省 $N^{-497/600}$。
* **定理 38 & 推论 39（二维整弦三次除数切换）**：利用恒等式 $3(x_2-y_1)(x_2-y_2)(-y_1-y_2) = (\ell-x_1)^3 - c + x_1^3$，无条件证明固定二维整弦表示数 $R_2(\ell, c) \ll_\varepsilon M^\varepsilon N$，从而固定一阶矩缺陷 $\lambda$ 的切片能量 $E_\lambda \ll_\varepsilon M^\varepsilon S^3 N^{-2/3}$（强于直接调用 [Lai–Wu (`arXiv:2611.32210v1`)](https://arxiv.org/html/2611.32210v1) 的 $N^{-1/23750}$）。
* **定理 42（排除近全质量二维小倍增提升）**：由定理 38 反推 $|E-E| \gg_\varepsilon M^{-\varepsilon}|E|^2/N$，证明标量 BSG 集合不能无损提升为二维小倍增集合。
* **两条极简充分闭环接口与部分互素 CRT 分支**：
  * **定理 40–41**：只需强制平行边一阶矩差 $\lambda_* \equiv b(\mathbf{q},\mathbf{a}) \pmod{h_*}$（$h_* > N^{122/75}$），即省 $N^{-1/15}$ 全局闭合；
  * **定理 43 & 推论 44**：四条对面长根差 CRT 唯一恢复第四方向 $t$；若落入三阶差分短水平宽度 $N^{103/300}$，即省 $N^{-22/75}$；
  * **定理 46–47**（借鉴 [`subfish-zhou/goldbach-lean`](https://github.com/subfish-zhou/goldbach-lean) 补因子切换）：枚举补因子轮廓 $\mathbf{D}$ 仅需 $M^\varepsilon$；若存在 $\deg P < 8$ 的非零多项式被八个对面 $e_i(t) = (t+a_i)/D_i$ 共整除，即省 $N^{-13/15}$ 全局闭合。

---

## 二、已严格排查并排除的死胡同与反例边界

1. **Round 31 模 $L$ 稀疏模型**：所有 $x^3 \bmod L$ 分散、16 条带互异且低 2-adic 赋值，但 $C_4^{\mathrm{distinct}} = 0$。
2. **Round 32 抽象模 $L^2$ 进位模型（定理 30）**：满足全局 $x^3 \bmod L^2$ 单射、$r_{L^2}(c) \le 1$、16 条带互异，但 $C_4^{\mathrm{distinct}} \gg S^5$。
3. **Round 32 跨度饱和**：双簇模型在 $[M/2, M]$ 饱和 $\sum \Delta_j \le M$。
4. **Round 34 四重本地障碍**：
   * $(2,1),(5,4)$ 否定 $e_i$ 自动整除合并三阶矩判别式；
   * Hasse 界 + Hensel 提升证明固定立方值后水平差在局部 $p$-adic 上仍有正比例自由度；
   * $\frac{ds}{dh} = \frac{2xy}{x+y}$ 证明跨块双弦在 $(\lambda,\mu)$ 平面 Jacobian 非零；
   * 线性形式盒模型（$\prod e_\omega \gg N^{6092/75}$）证明独占因子乘积超额本身不能推出统一低次多项式整除。

---

## 三、Lean 4.36.0 形式化验证清单（全部零报错、无 `sorry`）

* `Cut5b31165d.lean`：父节点 `5b31165d` 的 `Child 1 + Child 2` 合并定理。
* `Child1Proof.lean`：存在 2-vs-2 多项式值碰撞的 8 元组上界 $\ll M^\varepsilon |A|^5$ 完整证明。
* `Rounds30to32Core.lean`：模 $2^k$ 奇单位群立方单射性（`odd_cube_mod_pow2_inj`）、定理 24 端点同余（`endpoint_congruence_of_cube_diff`）、$L^3$ 整除刚性（`zero_of_dvd_pow3_of_abs_lt`）、块区间同余计数上界（`card_filter_mod_interval_le`）。
* `Rounds33to34Core.lean`：定理 38 三次乘积因式分解与两两和恢复（`chord_sum_cubic_factor`, `eq_of_pairwise_sums_eq`）、定理 46 补因子整除（`gcd_add_dvd_sub`）、引理 35 加权超平面 $\ge 7/10$ 分离（`weighted_hyperplane_separation`）。
