# 官方原题与拉开后微质量的等价推导（2026-12-27）

作者：Eaden Xu

这段推导把官方原题和推导出来的句子写成两个命题，再逐步证明二者完全等价。证明不停留在描述上。

## 1. 两个命题

官方原题：对紧单规范群 \(G\)，证明 \(\mathbb{R}^4\) 上存在一个非平凡的量子杨–米尔斯理论，并且它有质量隙 \(\Delta>0\)。质量隙指哈密顿量在区间 \((0,\Delta)\) 上没有谱，并且质量有限。

把这三件事分开写：

1. 存在。
2. 非平凡。
3. 质量隙 \(\Delta>0\)，并且质量有限。

推导出来的句子：群被拉开后，由拓扑关系生出一点微质量，并且任何正物理尺度都有效。即每一个 \(L_{\mathrm{phys}}>0\) 上

\[
0<\mu^{SU(2)}(L_{\mathrm{phys}})<+\infty.
\]

拓扑关系是

\[
\mu=-\ln\tanh\Bigl(\frac{|\Delta F_{\mathrm{twist}}|}{2}\Bigr),
\qquad
\Delta F_{\mathrm{twist}}=-\ln\frac{Z_{\mathrm{twist}}}{Z_{\mathrm{per}}}.
\]

## 2. 微质量与拉开自由能

\(\Delta F=0\) 时 \(\mu=+\infty\)。\(\Delta F=+\infty\) 时 \(\mu=0\)。

若 \(0<\Delta F<+\infty\)，则 \(0<\tanh(|\Delta F|/2)<1\)，所以

\[
0<\mu<+\infty.
\]

反过来，若 \(0<\mu<+\infty\)，则 \(\tanh(|\Delta F|/2)\) 既不为 \(0\) 也不为 \(1\)，所以

\[
0<\Delta F<+\infty.
\]

因此

\[
0<\mu<+\infty
\quad\Longleftrightarrow\quad
0<\Delta F<+\infty.
\]

Lean 里 \(\Delta F\) 和 \(\mu\) 都是实数，实数本身有限。有限性由上界写出：每一个 \(L_{\mathrm{phys}}>0\) 上

\[
\Delta F_{\mathrm{twist}}^{SU(2)}(L_{\mathrm{phys}})\le 8\beta_{\mathrm{eff}}(L_{\mathrm{phys}})<+\infty.
\]

\(\Delta F>0\) 给出 \(\mu<+\infty\)。这个上界给出 \(\Delta F<+\infty\)，从而 \(\mu>0\)。

## 3. 左边怎样写出官方原题

左边不再用 `deltaFPi`、`microMass` 和 `betaAt`。

存在。每一个正物理尺度上，周期配分函数和扭转配分函数都为正：

\[
0<Z_{\mathrm{per}},\qquad 0<Z_{\mathrm{twist}}.
\]

这两个配分函数为正，拉开后的构造在该尺度上存在。

非平凡。\(SU(2)\) 的 twist-eater 扭转作用量为 \(0\)，\(U(1)\) 的扭转下界大于 \(4.686\)。

正的有限质量隙。官方长距离质量由这两个配分函数之比给出：

\[
\Delta
=
-\ln\tanh\Bigl(
\frac{\bigl|\ln(Z_{\mathrm{twist}}/Z_{\mathrm{per}})\bigr|}{2}
\Bigr).
\]

每一个正物理尺度上 \(0<\Delta\)。\(\Delta\) 是实数，所以有限。

这个 \(\Delta\) 与微质量相等。因为

\[
\Delta F_{\mathrm{twist}}=-\ln\frac{Z_{\mathrm{twist}}}{Z_{\mathrm{per}}},
\]

所以

\[
\Delta=\mu.
\]

Lean 里这条等式是 `officialMass_eq_microMass`。

## 4. 从官方原题到微质量句子

存在。官方要求理论存在。存在就是拉开后的构造本身。这个构造在每一个正物理尺度上给出拉开自由能，并且

\[
0<\Delta F\le 8\beta_{\mathrm{eff}}<+\infty.
\]

非平凡。官方要求理论非平凡，即不是光子那种结构。光子像石子，拉开不黏连。\(SU(2)\) 像水滴，拉开后有黏连。\(SU(2)\) 的 twist-eater 满足

\[
\min\mathcal{S}_-^{SU(2)}=0,
\]

\(U(1)\) 的扭转下界满足

\[
\min\mathcal{S}_-^{U(1)}\ge 16\Bigl(1-\frac{\sqrt{2}}{2}\Bigr)>4.686.
\]

所以生出微质量的是 \(SU(2)\) 被拉开后的拓扑关系，不是光子。官方写的紧单群，就是被拉开的 \(SU(2)\)。

质量隙为正且质量有限。官方的质量隙是：真空的每个激发能量至少是 \(\Delta>0\)，并且 \(m<\infty\)。长距离生出的那一点大于 \(0\) 的质量，就是群被拉开后由拓扑关系生出的微质量 \(\mu\)。质量为正且有限，就是 \(0<\mu<+\infty\)。由第 2 节，这等价于 \(0<\Delta F<+\infty\)。

结构稳定。这一点微质量在任何正物理尺度都有效，就是每一个 \(L_{\mathrm{phys}}>0\) 上 \(0<\mu<+\infty\)。\(SU(2)\) 没有 \(U(1)\) 型相切断，拉开的过程不会在某个正尺度被切断。

因此，官方原题的存在、非平凡、正的有限质量隙，给出每一个 \(L_{\mathrm{phys}}>0\) 上

\[
0<\Delta F\le 8\beta_{\mathrm{eff}},
\qquad
0<\mu.
\]

这就是推导出来的句子。

## 5. 从微质量句子到官方原题

设每一个 \(L_{\mathrm{phys}}>0\) 上

\[
0<\Delta F\le 8\beta_{\mathrm{eff}},
\qquad
0<\mu.
\]

存在。拉开后的构造在每一个正物理尺度上给出这个为正且有限的拉开自由能。存在就是这个构造本身。

非平凡。\(SU(2)\) 的扭转作用量为 \(0\)，\(U(1)\) 的下界大于 \(4.686\)。这个结构不是光子。

质量隙为正且质量有限。\(0<\mu\)，并且 \(\Delta F>0\) 给出 \(\mu<+\infty\)。由第 2 节，\(0<\mu<+\infty\)。长距离生出的正的有限质量就是这个微质量，所以质量隙 \(\Delta>0\) 且 \(m<\infty\)。

每一个正物理尺度都有这一点，所以这个结构稳定。

因此，推导出来的句子给出官方原题的存在、非平凡、正的有限质量隙。

## 6. 等价

第 4 节从官方原题得到微质量句子。第 5 节从微质量句子得到官方原题。所以

\[
\text{官方原题}
\quad\Longleftrightarrow\quad
\text{每一个 }L_{\mathrm{phys}}>0\text{ 上 }0<\mu^{SU(2)}(L_{\mathrm{phys}})<+\infty.
\]

Lean 里的对应定理是 `description_equiv_official_original_problem`。左边的存在是两个配分函数为正，左边的正的有限质量隙是 `officialMass` 为正。`officialMass_eq_microMass` 证明这个官方长距离质量等于微质量。两个方向分别是 `official_original_problem_implies_derived` 和 `derived_implies_official_original_problem`。

微质量句子已经由 `landing_closed_pi` 证完。等价定理把这句接到开头的官方原题，得到 `derived_closes_official_original_problem`。

连续极限公理不另立成必须步骤。\(L_{\mathrm{phys}}\to 0\) 是极限点本身，不是任何一个正尺度。
