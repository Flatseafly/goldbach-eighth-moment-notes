# 三次多项式八阶矩攻关全景总结与交接档案

**更新时间**：2026-11-29  
**目标命题**：`L-goldbach-polynomial-eighth-moment-support`（根命题当前 397 分；深度残差线 `02aab4ac` 190 分 → `98e77cf5` 113 分 → `5b31165ddb202c44682a5942` 14 分）

---

## 一、攻城总进度与核心判定

1. **Lean 工程与线上落袋现状（本机活跃租约已全部清零）**：
   - **已 `ACCEPTED` 落袋**：
     - `L-goldbach-cut-8602eac833432e418e0cb523`（**14 pts**, `prove`）：[Task8602eac833432e418e0cb523.lean](file:///d:/Users/Flatseafly/Documents/ChatGPT/哥猜/goldbach-flatseafly-24c1-c1/lean/Conjectures/Cuts/Task8602eac833432e418e0cb523.lean)（1329 行）
     - `L-goldbach-cut-98e77cf508c112c342549166`（**1 pt**, `cut`）：[Cut3383916ab9fd9ac010b14059.lean](file:///d:/Users/Flatseafly/Documents/ChatGPT/哥猜/goldbach-flatseafly-98e7/lean/Conjectures/Cuts/Cut3383916ab9fd9ac010b14059.lean)（112 行）
     - `L-goldbach-cut-0bdbdef3950ae4dd3261764a`（**5 pts**, `prove`）：[Task0bdbdef3950ae4dd3261764a.lean](file:///d:/Users/Flatseafly/Documents/ChatGPT/哥猜/goldbach-flatseafly-98e7-c1/lean/Conjectures/Cuts/Task0bdbdef3950ae4dd3261764a.lean)（863 行）
   - **本机待留存核心储备草稿**（位于 [goldbach-lean-env](file:///d:/Users/Flatseafly/Documents/ChatGPT/哥猜/goldbach-lean-env)，均 0 `sorry/admit` 且已编通）：
     - [DraftCubicMahlerAffineProof.lean](file:///d:/Users/Flatseafly/Documents/ChatGPT/哥猜/goldbach-lean-env/lean/Conjectures/Cuts/DraftCubicMahlerAffineProof.lean)（1584 行，`cubic_triple_rectangle_fiber_bound`）及其他储备草稿。
   - **公开讨论区贡献**：已在仓库发布 Discussion [`#5737`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5737)，汇总 12 互异全长弦归约、六差值矩形及平方筛瓶颈并向社区征集思路。
2. **总体数学攻城进度**：
   - **已彻底打穿/封死的外围与结构分支**：全部局部匹配、小总和差、固定线性缺陷（仓库 `CubicFixedLinearDefect`）、Target-hit 命中原像、低乘性秩 / 固定 $S$-光滑数（$O_r(N^4)$）、任意共享端点的六差值矩形（$\le 60 N^5$）、所有含非满尺度弦及近距离跨边配对的碰撞（$E_4^{\text{near}}(A,M^{1-\sigma})\ll M^\varepsilon N^{6-\sigma}$）、以及共享仿射形状的八元碰撞（$E_4^{\text{aff}}(A)\ll N^{40/9}=o(N^5)$）。
   - **尚未突破的核心硬核**：任意无结构临界稀疏集合（$N\asymp M^{1/2}$）的全局固定幂次节省 $\kappa>0$ 仍未解决，且尚未构造出能推翻母题的渐近反例（$E_4\gg N^{5+\eta}$）。全网社区（见 [`#5542`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5542) 与 [`#5689`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5689)）目前同样卡在三次不可约核心上，且尚未公开推进到我们的第 5–9 轮进展。

---

## 二、与 GPT 第 1–9 轮讨论的核心数学突破清单（均已独立验证）

| 轮次 | 核心推进与严格定理 | 核心公式 / 结论 | 状态与边界 |
|---|---|---|---|
| **1–4 轮** | GAP / AP 覆盖与一维缺陷框架 | 排除 $W/(g^{1/3}H^2)$ 小跨越二维 GAP | 多参数族、无短尺度 GAP 仍无法收口 |
| **5 轮** | Hadamard 变换四元纤维 & 二对二乘积判别式 | $R_4(S,Q,T)\le 48D^2\implies C_{4,P}(h,k)\ll M^\varepsilon N^4$<br>$\mathcal D(h,k,l)=h^4+3k^2-4hl$ 给出无共享四重部分缺陷界 $8D_*N^2$ | 纯代数恒等式 1000 组实测通过；缺全局网格支撑集收缩 |
| **6 轮** | **素数最小 $p$-进赋值分层**（免 VMT / 免子空间定理）<br>**六差值矩形耦合（定理 D）**<br>**常数双重收紧（14 节）** | 固定乘性秩 $r$：$E_{4,X^3}(A)\le 28^{4r}N^4$，一般 $P$ 得 $\Theta_{P,r}(N^4)$；调用 ESS 得 `5-Smooth` 八互异仅 $O_r(N^2)$。<br>$E_{4,P}(A)\ll L^2N^4\mathcal Q(V)^{1/3}+LN^{17/3}$。<br>$r_2(n)\le 4\tau(n) \implies R_4(S,Q,T)\le 12D$。 | 彻底终结 `5-Smooth`/固定 $S$-unit 反例方向；`M=6..12` 穷举与 $n<1000$ 全数通过 |
| **7 轮** | **六差值共享端点退化剥离**<br>**Heath-Brown 平方筛短弦排除**<br>**实数反例封路** | $\mathcal Q_{\text{overlap}}(V)\le 60N^5$，$\mathcal Q_{\le 5}(V)\ll N^4$；<br>$T(A,[1,M^{1-\sigma}])\ll M^\varepsilon N^{4-\sigma}\implies \mathcal Q_{\text{short}}\ll M^\varepsilon N^{6-\sigma}$。<br>实数集 $A_p^{\mathbb R}=\{(p^4c)^{1/3}\}$ 证伪纯实数关联路线（$\mathcal Q_{12\mathrm{dist}}\gg N^6$）。 | 证明整数性与高度 $M\asymp N^2$ 必须进入核心证明；仅剩 **12 互异全长弦** |
| **8 轮** | **跨边近配对八阶矩（定理 A1/A2）**<br>**12 互异全长弦进位反例**<br>**去对角平方筛精确障碍** | $E_4^{\text{near}}(A,M^{1-\sigma})\ll M^\varepsilon N^{6-\sigma}$；宏块每块至多 3 点且必成 $K_4$ 有向三循环。<br>找到基准原子 `A0 = {6,18,26,52,58,72,80,86,104,174,176,180}` 及其 $D_3=\frac{18}{25}H^3, D_0=-22488K_0^2+O(K_0)$ 宏进位实例。 | 证伪“宏块无进位刚性”；双边筛丢掉第三约束 $z-v-w\in V$ 会卡在 $R^2N^6$ |
| **9 轮** | **频率侧：主弧统一排除 + 卷积不混合 + 三阶谱迹**<br>**算术几何：高亏格曲线仿射复制定理** | 排除全部有理弧 $q\le M^{3/2-\delta}$（$\int_{\mathfrak M}|F|^8\ll M^\varepsilon N^{6-2\delta}$）；高能量迫使 $\mathsf E_{\mathbb T}(\mathcal R)\ge N^{-5\kappa}\mu^3$、稳定秩 $\ll N^{3\kappa}$ 及三阶闭合相位迹比 $\Theta(\nu)\ge N^{-O(\kappa)}$（均匀基准 $M^{-1/2}$）。<br>仿射曲线 $\deg=3^{k-2},g=1+(k-3)3^{k-2}$，调用 Walsh 2015 得 **$E_4^{\text{aff}}(A)\ll N^{40/9}=o(N^5)$**，Faltings 得 `A0` 复制有限模板数 $J_0$。 | 仅三阶谱迹 $\mathcal T(\nu)\ll M^{3/2-\delta+\varepsilon}$ 属待攻克核心猜想，其余定理均严格成立 |
| **10 轮** | **三阶谱迹模数反集中 + 大因子消除**<br>**免 Walsh/Faltings 初等 9 阶行列式仿射界** | 任意剩余类质量界 $\sum_{t\equiv b\pmod q}|\widehat\nu(t)|^2 \le \frac{C_q(A)}{\mu\lambda^2N^2}$；剥离所有 $q_*\ge M^{1/2+\sigma}$ 的大公共因子谱三角形至 $M^{3/2-\sigma/2+\kappa+\varepsilon}$（重复矩阵指标仅 $M^{1+O(\kappa)}$）。<br>纯初等 9 阶模素数行列式 + 9 次消元多项式 $H(X)$ 给出 $\#\{(x,y)\in[1,M]^2:ax^3+by^3=c\}\ll M^{17/36} \implies$ **$E_4^{\text{aff}}(A)\ll N^{5-1/18}$**（升阶极限 $N^{14/3}$）。 | 二元三次整点界、大公共因子谱三角形及 $E_4^{\text{aff}}\ll N^{5-1/18}$ 完全初等闭合；三阶迹仅剩小公共因子三角形（缺 $f^2=\mu^{-1}f$ 卷积幂等相位兼容性利用） |
| **11 轮** | **主弧主项整体删除 + 中等振幅误差归约**<br>**初等平面代数曲线、二次曲线与立方和曲面刚性**<br>**任意低维代数关联 $\kappa=1/3$ 与二参数 $N^5$ 界** | 1. 算子 Schur 界给出 $\|\mathcal U\|_{\text{op}}\ll M^{3/8+\kappa/4+\varepsilon}$，彻底从三阶迹中删除全部 $q\le M^{3/2}$ 经典主弧主项与极大/低振幅区：$\mathcal T(\nu)=\operatorname{Tr}(\mathcal D_{\text{mid}}^3)+O(M^{3/2-\delta_0})$。<br>2. 免 Bombieri–Pila 初等平面曲线整点 $\ll_{d,\varepsilon} M^{1/d+\varepsilon}$；非抛物二次曲线 $\ll_\varepsilon M^\varepsilon$；正立方和曲面禁止 $\deg\le 2$ 参数曲线（判别式 $-3(1+4s^3)\ne 0$）+ 结式重投影得固定次数三坐标代数关联 $E_4^{\text{rel},D}\ll N^{17/3}$（覆盖任意 2 参数与降维 3 参数有理族）；**二参数实际坐标有理图直达 $E_4^{\text{rat},2}(A)\ll_{D,\varepsilon}M^\varepsilon N^5$**。 | 已核验多项式恒等式与指数无误；剩余最后焦点：对 $\mathcal D_{\text{mid}}$ 保持复相位消去（目前绝对值网格均分仍卡 $M^{5/4+\kappa}$），以及尚未证明 $K_4$ 自动导出附加低次代数关系 |
| **12 轮** | **算术编码局部恢复刚性纲领（全新坐标系）**<br>**稀疏种子恢复定理（$N^{2/7}\to N$）**<br>**独立参数三阶交互壁垒** | 1. 发明**碰撞刚性码 $\mathscr L(A)$** 与**七项立方闭包 $\mathscr C_M(B)$**，无条件证明：高能量 $E_4\ge N^{6-\kappa}$ 强迫核心子集 $|A_*|\gg M^{-\varepsilon}N^{1-\kappa/6}$ 满足极低线性变形维数 $d_{\text{rig}}(A_*)\ll M^\varepsilon N^\kappa$、近线性支撑距离 $\gg M^{-\varepsilon}N^{1-\kappa}$。<br>2. 随机二阶矩抽样严格证明：存在规模 $|B|\asymp N^{(2+2\kappa)/7}$ 的小种子字典，以 $\pm 1$ 七项立方闭包一次恢复 $\gg M^{-\varepsilon}N^{1-\kappa/6}$ 个真实立方，形成严谨闭环：**只需证明闭包上界 $|\mathscr C_M(B)|\ll M^\varepsilon m^{7/2-\delta_c}$ 即立即得无条件 $\kappa>0$**。<br>3. 对独立仿射数字参数族证得三阶交互覆盖壁垒 $W^3\le \sum_{i=1}^7 W_i^3 \implies |\text{生成立方}|\le m^{7^{1/3}}\approx m^{1.913}$（远低于临界 $3.5$）。 | 数学闭环 100% 严密；本地 Rust SA 实测（`m=12..20, M=m^7`）最高仅达 $\gamma\approx 1.10$（与 $3.5$ 有 2.4 阶安全余量）；唯一待攻克枢纽是如何将三阶交互壁垒推广至一般非显式参数整数种子集 $B$ |

---

## 三、本地 Rust `-O3` 数值实验全集关键实测锚点

全部实验代码保存在对话 `scratch/` 目录：
- [cubic_probe.rs](file:///C:/Users/Flatseafly/.gemini/antigravity/brain/1660023c-54ab-4329-972c-ae7fcf4b7ee0/scratch/cubic_probe.rs) / [cubic_probe_v2.rs](file:///C:/Users/Flatseafly/.gemini/antigravity/brain/1660023c-54ab-4329-972c-ae7fcf4b7ee0/scratch/cubic_probe_v2.rs)：验证 `ShortInt[1..N]` 为能量绝对最高峰；反短区间退火自发收敛至 $2\mathbb Z/3\mathbb Z$；`5-Smooth` 为非短区间最强共振结构，但在大尺度 $M=10000\to 40000$ 下 $E_3/N^3$ 由 `6.489` 缓降至 `6.312`（与第 6 轮定理 C 预测的 $6N^3+O_r(N^2)$ 相符）。
- [am_probe.rs](file:///C:/Users/Flatseafly/.gemini/antigravity/brain/1660023c-54ab-4329-972c-ae7fcf4b7ee0/scratch/am_probe.rs)：证伪第 4 轮构造 $A_m=\{t^3+j\}$，$m=10..25$ 下 `8dist` 碰撞全为 `0`，$|V|=N(N-1)+1$ 呈严格差集 Sidon 性质（二阶倍增达 `77.75..1041.25`）。
- [q_rect_probe.rs](file:///C:/Users/Flatseafly/.gemini/antigravity/brain/1660023c-54ab-4329-972c-ae7fcf4b7ee0/scratch/q_rect_probe.rs)：在 `N=16..48` 下实测 $\mathcal Q(V)$，`FullSpanAP` 与 `RandomSparse` 精确等于 $2N(N-1)(N-2)(N-3)$（`N=48` 时 `1.7594 N^4`），即使 `ShortInt[1..48]` 也仅 `2.1808 N^4`（$\log_N\mathcal Q=4.201$），证明非平凡增量仅约 `0.42 N^4`。
- [spectral_trace_probe.rs](file:///C:/Users/Flatseafly/.gemini/antigravity/brain/1660023c-54ab-4329-972c-ae7fcf4b7ee0/scratch/spectral_trace_probe.rs)：80,000 独立均匀频率（$\tau=0.50$）下，`ShortInt[1..32]` 跨形状 8-互异碰撞达 $J_{\text{mix}}=0.27720 N^5$（`N=24` 为 `0.17969 N^5`），卷积不混合 $\text{diff}_2=0.1947$、$\text{diff}_4=0.0873$ 显著超出理论下界，而全区间 Weyl 三阶迹比 $\Theta(\nu)=0.03083$ 贴回均匀基准 $M^{-0.5}=0.03125$。
- [closure_probe.rs](file:///C:/Users/Flatseafly/.gemini/antigravity/brain/1660023c-54ab-4329-972c-ae7fcf4b7ee0/scratch/closure_probe.rs)：在真实临界窗口 $M=m^7$ 实测七项立方闭包 $|\mathscr C_M(B)|$（`elapsed 86.78s`）：`m=12`（临界 $m^{3.5}=5986$）时 `ShortInt=3`（$\gamma=0.5579$）、`5Smooth=6`（$\gamma=0.7831$）、随机 SA=`0`；`m=16`（临界 $16384$）时 `ShortInt=6`、SA 最高 `8`（$\gamma=0.7925$）、`5Smooth=18`（$\gamma=1.0620$）；`m=20`（临界 $35777$）时 `ShortInt=8`（$\gamma=0.7335$）、`5Smooth=26`（$\gamma=1.1002$），距离 $7/2=3.5$ 均有 2.4 个指数级安全余量。

---

## 四、后续接力方向（未来换新账号/新窗口重启时直接切入）

1. **理论主攻（两条最锐利开口，不再回头摸平方筛/低秩/实数几何）**：
   - **开口 A（频域三阶谱迹 $\mathcal T(\nu)$ 小公共因子相位约束）**：第 10 轮已将重复指标压至 $M^{1+O(\kappa)}$、大公共因子谱三角形（$q_*\ge M^{1/2+\sigma}$）压至 $M^{3/2-\sigma/2+\kappa+\varepsilon}$，且用无有效相位的局部模型 $a_0$ 验证了剩余小公共因子三角形必卡在 $M^{3/2}$；后续只需在小公共因子三角形 $\operatorname{Tr}(B^3)$ 上接入全局卷积幂等约束 $\sum_s a(s)a(t-s)=\mu^{-1}a(t)$（及 $M^{-1/2}\le\Theta(\nu)\le 1$ 对应的去重复无偏迹估计 $\widehat T_2,\widehat T_3$，需 100 万–300 万独立样本验证）。
   - **开口 B（完整三重 $K_4$ 平方筛）**：若回到整数域，不准丢掉第三边 $z-v-w\in V$，将三条判别式乘积同步打入字符平均，核验能否压制双边筛的对角 $R^2N^6$。
2. **Lean 4 低成本切题储备（仅需工程化，数学已全闭合）**：
   - **最高优先级新增切分弹药（第 10 轮刚实现纯初等闭合）**：9 阶整数行列式二元三次整点界 $|S|^{36}\le C M^{17}$（仅需 Bertrand 素数、$\mathbb Z/p^9\mathbb Z$ 逆元与 9 次消元多项式 $H(X)$），直接证得 **$E_4^{\mathrm{aff}}(A)\ll N^{5-1/18}$**，可直接作为高分母题的新一刀 `cut` 吃掉全部左右共享仿射形状的八元碰撞分支；
   - 原有已闭合纯初等储备：**（1）$r_2(n)\le 4\tau(n) \to R_4\le 12D$**、**（2）免积分素数分层 $E_{4,X^3}\le 28^{4r}N^4$**、**（3）$\mathcal Q_{\text{overlap}}(V)\le 60 N^5$ + 定理 D 有限求和版**、以及 **（4）定理 A1 近距离跨边配对 $E_4^{\text{near}}\ll M^\varepsilon N^{6-\sigma}$**。
3. **数值搜索更新规则（如重启 $J_{\text{mix}}$ 退火）**：在原有反短区间/反光滑过滤基础上，必须补充剩余类过滤 $\max_{q\ge 2,\,r}|A\cap(r+q\mathbb Z)|\le 19$（实测仅检查素数 $p\le 53$ 即可），以防退火逃逸至 $31[1,31]\cup\{1024\}$ 这类仍具 $J_{\text{mix}}=0.2281$ 的缩放短区间核心。
3. **关注社区动态**：定期查收 GitHub Discussion [`#5737`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5737) 与 [`#5542`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5542) 后续其他高阶模型或研究者的回复。
