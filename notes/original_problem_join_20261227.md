# The landing for the original problem: the average after cancellation, a finite positive micro-mass, and no U(1)-type cutoff for SU(2) (2026-12-27)

Author: Eaden Xu

No new construction is introduced. Lean is not consulted here. The one-loop asymptotics are not substituted into the finite \(\beta_{\mathrm{eff}}\). Whether the action remains of Wilson type in a neighborhood or after blocking is not introduced as a separate step.

What the original problem requires to prove is: after the group is pulled apart, a topological relation gives birth to a little micro-mass, and this is effective at every positive physical scale. That is, for every \(L_{\mathrm{phys}}>0\),

\[
0<\mu^{SU(2)}(L_{\mathrm{phys}})<+\infty.
\]

## 1. The topological relation

\[
\mu=-\ln\tanh\Bigl(\frac{|\Delta F_{\mathrm{twist}}|}{2}\Bigr),
\qquad
\Delta F_{\mathrm{twist}}=-\ln\frac{Z_{\mathrm{twist}}}{Z_{\mathrm{per}}}.
\]

If \(\Delta F=0\), then \(\mu=+\infty\). If \(\Delta F=+\infty\), then \(\mu=0\). Therefore, \(0<\mu<+\infty\) if and only if \(0<\Delta F<+\infty\).

## 2. The average after cancellation is given by the twisted sheet factor

\[
\frac{Z_{\mathrm{twist}}}{Z_{\mathrm{per}}}
=
\mathbb{E}_{\nu_+}\bigl[w(B)\bigr]
=
\mathbb{E}_{\mu_+}\!\left[
\exp\Bigl(-2\beta\sum_{p\in\Sigma}\chi(U_p)\Bigr)
\right].
\]

The denominator is the whole periodic partition function and is part of the construction. Every bulk configuration remains in the average.

Fix the physical cell \(L=2\), with \(|\Sigma|=4\). On the whole link space,

\[
\exp\Bigl(-2\beta\sum_{p\in\Sigma}\chi(U_p)\Bigr)\ge e^{-8\beta}.
\]

Thus, for every bulk configuration, \(w(B)\ge e^{-8\beta}\), and hence

\[
\mathbb{E}_{\nu_+}\bigl[w(B)\bigr]\ge e^{-8\beta}.
\]

The coupling on the fixed physical cell is the finite value \(\beta_{\mathrm{eff}}(L_{\mathrm{phys}})\) at that scale. It is finite for every \(L_{\mathrm{phys}}>0\), so

\[
\Delta F_{\mathrm{twist}}^{SU(2)}(L_{\mathrm{phys}})\le 8\beta_{\mathrm{eff}}(L_{\mathrm{phys}})<+\infty.
\]

This statement is a lower bound on the full measure. It does not substitute the one-loop powers for \(\beta\to\infty\). The constant 8 depends only on the twisted sheet of this fixed cell, and refinement does not change it.

## 3. The free energy of pulling apart is positive

For even \(L\ge 2\) and finite \(\beta>0\), reflection positivity gives

\[
0<\frac{Z_{\mathrm{twist}}}{Z_{\mathrm{per}}}<1,
\]

and therefore \(\Delta F>0\). The fixed cell \(L=2\) is even.

## 4. The landing

Section 2 shows that \(\Delta F\) is finite, and Section 3 shows that \(\Delta F\) is positive. Therefore, for every \(L_{\mathrm{phys}}>0\),

\[
0<\Delta F_{\mathrm{twist}}^{SU(2)}(L_{\mathrm{phys}})<+\infty,
\qquad
0<\mu^{SU(2)}(L_{\mathrm{phys}})<+\infty.
\]

The point \(L_{\mathrm{phys}}\to 0\) is the limit point itself, not any positive scale.

## 5. SU(2) has no U(1)-type cutoff

The geometric twisted action of \(U(1)\) satisfies

\[
\min\mathcal{S}_-^{U(1)}=L^4\Bigl(1-\cos\frac{\pi}{L^2}\Bigr)\ge 16\Bigl(1-\frac{\sqrt{2}}{2}\Bigr)>4.686.
\]

The \(SU(2)\) twist-eater satisfies \(\min\mathcal{S}_-^{SU(2)}=0\), and its centralizer is \(\{\pm I\}\).

The global integral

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

does not split large fields from small fields. The positive wall of \(U(1)\) allows the cost of pulling apart to rise with the coupling. \(SU(2)\) has no such wall; the finite positive micro-mass at the landing is given by the full-measure lower bound in Section 2.

This is a contrast, used to show that the \(SU(2)\) landing does not pass through a \(U(1)\)-type cutoff. It is not an additional condition imposed on the landing.
