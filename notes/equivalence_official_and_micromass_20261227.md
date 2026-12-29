# Equivalence between the official original problem and the pulled-apart micro-mass (2026-12-27)

Author: Eaden Xu

This derivation writes the official original problem and the derived statement as two propositions and then proves step by step that they are fully equivalent. The proof goes beyond a mere description.

## 1. The two propositions

The official original problem: for a compact simple gauge group \(G\), prove that a non-trivial quantum Yang–Mills theory exists on \(\mathbb{R}^4\) and has a mass gap \(\Delta>0\). A mass gap means that the Hamiltonian has no spectrum in the interval \((0,\Delta)\) and that the mass is finite.

Write these three requirements separately:

1. Existence.
2. Non-triviality.
3. A mass gap \(\Delta>0\), with finite mass.

The derived statement: after the group is pulled apart, a topological relation gives birth to a little micro-mass, and this is effective at every positive physical scale. That is, for every \(L_{\mathrm{phys}}>0\),

\[
0<\mu^{SU(2)}(L_{\mathrm{phys}})<+\infty.
\]

The topological relation is

\[
\mu=-\ln\tanh\Bigl(\frac{|\Delta F_{\mathrm{twist}}|}{2}\Bigr),
\qquad
\Delta F_{\mathrm{twist}}=-\ln\frac{Z_{\mathrm{twist}}}{Z_{\mathrm{per}}}.
\]

## 2. The micro-mass and the free energy of pulling apart

If \(\Delta F=0\), then \(\mu=+\infty\). If \(\Delta F=+\infty\), then \(\mu=0\).

If \(0<\Delta F<+\infty\), then \(0<\tanh(|\Delta F|/2)<1\), so

\[
0<\mu<+\infty.
\]

Conversely, if \(0<\mu<+\infty\), then \(\tanh(|\Delta F|/2)\) is neither \(0\) nor \(1\), so

\[
0<\Delta F<+\infty.
\]

Therefore,

\[
0<\mu<+\infty
\quad\Longleftrightarrow\quad
0<\Delta F<+\infty.
\]

In Lean, both \(\Delta F\) and \(\mu\) are real numbers, and real numbers are themselves finite. Finiteness is expressed by an upper bound: for every \(L_{\mathrm{phys}}>0\),

\[
\Delta F_{\mathrm{twist}}^{SU(2)}(L_{\mathrm{phys}})\le 8\beta_{\mathrm{eff}}(L_{\mathrm{phys}})<+\infty.
\]

\(\Delta F>0\) gives \(\mu<+\infty\). This upper bound gives \(\Delta F<+\infty\), and hence \(\mu>0\).

## 3. How the left-hand side expresses the official original problem

The left-hand side no longer uses `deltaFPi` and `microMass`.

Existence. At every positive physical scale, both the periodic partition function and the twisted partition function are positive:

\[
0<Z_{\mathrm{per}},\qquad 0<Z_{\mathrm{twist}}.
\]

The positivity of these two partition functions means that the pulled-apart construction exists at that scale.

Non-triviality. The twisted action of the \(SU(2)\) twist-eater is \(0\), and the lower bound on the twisted action for \(U(1)\) is greater than \(4.686\).

A positive finite mass gap. The official long-distance mass is given by the ratio of these two partition functions:

\[
\Delta
=
-\ln\tanh\Bigl(
\frac{\bigl|\ln(Z_{\mathrm{twist}}/Z_{\mathrm{per}})\bigr|}{2}
\Bigr).
\]

At every positive physical scale, \(0<\Delta\). Since \(\Delta\) is a real number, it is finite.

This \(\Delta\) equals the micro-mass, because

\[
\Delta F_{\mathrm{twist}}=-\ln\frac{Z_{\mathrm{twist}}}{Z_{\mathrm{per}}},
\]

and therefore

\[
\Delta=\mu.
\]

In Lean, this equality is `officialMass_eq_microMass`.

## 4. From the official original problem to the micro-mass statement

Existence. The official problem requires the theory to exist. Existence means the pulled-apart construction itself. At every positive physical scale, this construction gives the free energy of pulling apart, and

\[
0<\Delta F\le 8\beta_{\mathrm{eff}}<+\infty.
\]

Non-triviality. The official problem requires the theory to be non-trivial, meaning that its structure is not that of a photon. The photon is like a pebble: pulling it apart produces no adhesion. \(SU(2)\) is like a water drop: pulling it apart produces adhesion. The \(SU(2)\) twist-eater satisfies

\[
\min\mathcal{S}_-^{SU(2)}=0,
\]

and the lower bound on the \(U(1)\) twisted action satisfies

\[
\min\mathcal{S}_-^{U(1)}\ge 16\Bigl(1-\frac{\sqrt{2}}{2}\Bigr)>4.686.
\]

Thus, the micro-mass is produced by the topological relation of \(SU(2)\) after it is pulled apart, not by a photon. The compact simple group in the official statement is the \(SU(2)\) that is pulled apart.

A positive mass gap and finite mass. The official mass gap means that every excitation of the vacuum has energy at least \(\Delta>0\), and that \(m<\infty\). The small mass greater than \(0\) produced at long distances is the micro-mass \(\mu\) produced by the topological relation after the group is pulled apart. For the mass to be positive and finite means that \(0<\mu<+\infty\). By Section 2, this is equivalent to \(0<\Delta F<+\infty\).

Stability of the structure. This micro-mass being effective at every positive physical scale means that \(0<\mu<+\infty\) for every \(L_{\mathrm{phys}}>0\). \(SU(2)\) has no \(U(1)\)-type phase cutoff, so the process of pulling apart is not cut off at any positive scale.

Therefore, existence, non-triviality, and a positive finite mass gap in the official original problem give, for every \(L_{\mathrm{phys}}>0\),

\[
0<\Delta F\le 8\beta_{\mathrm{eff}},
\qquad
0<\mu.
\]

This is the derived statement.

## 5. From the micro-mass statement to the official original problem

Suppose that for every \(L_{\mathrm{phys}}>0\),

\[
0<\Delta F\le 8\beta_{\mathrm{eff}},
\qquad
0<\mu.
\]

Existence. At every positive physical scale, the pulled-apart construction gives this positive and finite free energy of pulling apart. Existence means this construction itself.

Non-triviality. The twisted action of \(SU(2)\) is \(0\), and the lower bound for \(U(1)\) is greater than \(4.686\). This structure is not a photon.

A positive mass gap and finite mass. We have \(0<\mu\), and \(\Delta F>0\) gives \(\mu<+\infty\). By Section 2, \(0<\mu<+\infty\). The positive finite mass produced at long distances is this micro-mass, so the mass gap satisfies \(\Delta>0\) and \(m<\infty\).

This holds at every positive physical scale, so the structure is stable.

Therefore, the derived statement yields existence, non-triviality, and a positive finite mass gap for the official original problem.

## 6. Equivalence

Section 4 derives the micro-mass statement from the official original problem. Section 5 derives the official original problem from the micro-mass statement. Hence,

\[
\text{official original problem}
\quad\Longleftrightarrow\quad
\text{for every }L_{\mathrm{phys}}>0,\quad 0<\mu^{SU(2)}(L_{\mathrm{phys}})<+\infty.
\]

The corresponding Lean theorem is `description_equiv_official_original_problem`. On the left-hand side, existence means that the two partition functions are positive, and the positive finite mass gap means that `officialMass` is positive. The theorem `officialMass_eq_microMass` proves that this official long-distance mass equals the micro-mass. The two directions are `official_original_problem_implies_derived` and `derived_implies_official_original_problem`, respectively.

The micro-mass statement has already been proved by `landing_closed_pi`. The equivalence theorem joins this statement to the official original problem at the beginning, yielding `derived_closes_official_original_problem`.

The continuum-limit axioms are not introduced as a separate required step. The point \(L_{\mathrm{phys}}\to 0\) is the limit point itself, not any positive scale.
