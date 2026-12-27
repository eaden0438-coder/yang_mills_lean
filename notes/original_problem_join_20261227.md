# 原题落点：相消后的平均、有限正微质量、SU(2) 无 U(1) 切断（2026-12-27）

作者：Eaden Xu

接着 `cutoff_dichotomy_joined_20261227.md`。不另给新构造。不看 Lean。不把一环渐近代进有限的 \(\beta_{\mathrm{eff}}\)。不把邻域或阻塞后是否仍是 Wilson 另立成一步。

原题要证明的事：群被拉开后，由拓扑关系生出一点微质量，并且任何正物理尺度都有效。即每一个 \(L_{\mathrm{phys}}>0\) 上

\[
0<\mu^{SU(2)}(L_{\mathrm{phys}})<+\infty.
\]

## 1. 拓扑关系

\[
\mu=-\ln\tanh\Bigl(\frac{|\Delta F_{\mathrm{twist}}|}{2}\Bigr),
\qquad
\Delta F_{\mathrm{twist}}=-\ln\frac{Z_{\mathrm{twist}}}{Z_{\mathrm{per}}}.
\]

\(\Delta F=0\) 时 \(\mu=+\infty\)。\(\Delta F=+\infty\) 时 \(\mu=0\)。所以 \(0<\mu<+\infty\) 当且仅当 \(0<\Delta F<+\infty\)。

## 2. 相消后的平均由扭转片因子给出

\[
\frac{Z_{\mathrm{twist}}}{Z_{\mathrm{per}}}
=
\mathbb{E}_{\nu_+}\bigl[w(B)\bigr]
=
\mathbb{E}_{\mu_+}\!\left[
\exp\Bigl(-2\beta\sum_{p\in\Sigma}\chi(U_p)\Bigr)
\right].
\]

分母是整个周期配分函数，是构造的一部分。每一个体组态都留在平均里。

固定物理单元 \(L=2\)，\(|\Sigma|=4\)。整个链空间上

\[
\exp\Bigl(-2\beta\sum_{p\in\Sigma}\chi(U_p)\Bigr)\ge e^{-8\beta}.
\]

所以每一个体上 \(w(B)\ge e^{-8\beta}\)，因而

\[
\mathbb{E}_{\nu_+}\bigl[w(B)\bigr]\ge e^{-8\beta}.
\]

固定物理单元上的耦合是该尺度有限的 \(\beta_{\mathrm{eff}}(L_{\mathrm{phys}})\)。每一个 \(L_{\mathrm{phys}}>0\) 上它有限，所以

\[
\Delta F_{\mathrm{twist}}^{SU(2)}(L_{\mathrm{phys}})\le 8\beta_{\mathrm{eff}}(L_{\mathrm{phys}})<+\infty.
\]

这一句是完整测度上的下界。它不代入 \(\beta\to\infty\) 的一环幂次。常数 8 只依赖这个固定单元的扭转片，细化不改变它。

## 3. 拉开自由能为正

偶数 \(L\ge 2\)、有限 \(\beta>0\) 上，反射正性给出

\[
0<\frac{Z_{\mathrm{twist}}}{Z_{\mathrm{per}}}<1,
\]

所以 \(\Delta F>0\)。固定单元 \(L=2\) 是偶数。

## 4. 落点

第 2 节给出 \(\Delta F\) 有限，第 3 节给出 \(\Delta F\) 为正。所以每一个 \(L_{\mathrm{phys}}>0\) 上

\[
0<\Delta F_{\mathrm{twist}}^{SU(2)}(L_{\mathrm{phys}})<+\infty,
\qquad
0<\mu^{SU(2)}(L_{\mathrm{phys}})<+\infty.
\]

\(L_{\mathrm{phys}}\to 0\) 是极限点本身，不是任何一个正尺度。

## 5. SU(2) 不会出现 U(1) 型切断

\(U(1)\) 的扭转几何作用量满足

\[
\min\mathcal{S}_-^{U(1)}=L^4\Bigl(1-\cos\frac{\pi}{L^2}\Bigr)\ge 16\Bigl(1-\frac{\sqrt{2}}{2}\Bigr)>4.686.
\]

\(SU(2)\) 的 twist-eater 满足 \(\min\mathcal{S}_-^{SU(2)}=0\)，中心化子是 \(\{\pm I\}\)。

全局积分

\[
\Delta F_{\mathrm{twist}}(\beta,L)
=
\int_0^\beta
\Bigl(
\mathbb{E}_{\mu_-}[\mathcal{S}_-]
-
\mathbb{E}_{\mu_+}[\mathcal{S}_+]
\Bigr)\,d\beta'
\]

不拆大场和小场。\(U(1)\) 的正墙使拉开代价可以随耦合上升。\(SU(2)\) 没有这堵墙，落点上的有限正微质量由第 2 节的完整测度下界给出。

这是对照，用来说明 \(SU(2)\) 的落点不经过 \(U(1)\) 那种切断。它不是落点上另加的条件。
