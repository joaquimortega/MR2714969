# M51. The irreducible components of a hypersurface

Part D4 of `M50_GeneralData.md`: the complete proof. Lean: `TesiOrtegaCerda/Chapter0/Components/Irreducible/` and `Chapter0/SquarefreePart.lean`; the theorems are `Cousin.irreducibleComponents_spec` and `IsCousinDatum.exists_isDivisor`.
The thesis states these facts without proof (chapter 0, §1).

Notation: `H` is a finite-dimensional complex space, `x ∈ E' = ℂ^{n-1}`, `w ∈ ℂ`, `M : E' × ℂ → E` a linear isomorphism, `B' = B ∩ {δ ≠ 0}`.

X analytic hypersurface of Ω ⊆ E (dim finite). R = regular part. X is closed in Ω (near p ∈ Ω,
X ∩ V is the zero set of a continuous function).

## 0. Two tools
T1 (order one). G holomorphic at (x1,a) in H×ℂ, G(x1,a)=0, ∂_wG ≠ 0 there: Weierstrass
preparation of degree 1 gives G = (w-α(x)) u, α holomorphic, α(x1)=a, u(x1,a) ≠ 0.
T2 (regular points). y ∈ R with equation g. Coordinates E ≅ ker dg(y) × ℂ, (k,t) ↦ y+k+tv,
dg(y)v = 1. By T1, X = {t = α(k)} near y. Hence y has arbitrarily small open neighbourhoods V
with X∩V preconnected (a graph over a ball) and X∩V ⊆ R (nearby dg ≠ 0).
Consequence: a connected component C of R is relatively open in X (y∈C ⇒ X∩V ⊆ C), and closed
in R.

## 1. Local model at p ∈ X (given any neighbourhood N of p)
f local equation, φ(x,w) = p + M(x,w) with f(p+M(0,·)) of finite order. Weierstrass:
f∘φ = W u, u ≠ 0, W monic in w with coefficients c_i(x), c_i(0)=0. Square-free part (as in
`Reduced.lean`): P with the same roots as W for each x, coefficients holomorphic in B = B(0,r),
δ holomorphic in B, δ≢0 near every
point, P(x,·) has simple roots if δ(x) ≠ 0. Shrink r: roots have |w| < ρ/2, and for x∈B,|w|<ρ:
φ(x,w) ∈ N∩Ω and φ(x,w) ∈ X ⇔ P(x,w)=0. B' = B∩{δ≠0}.

## 2. Facts
(a) A bounded locally constant function on B' is constant: Riemann extension to B; its
derivative vanishes on the dense set B', so on B; B convex. (So B' is "connected"; no
separate topology is needed.)
(b) Sheets. x1∈B', roots a_1..a_e of P(x1,·) distinct, ∂_wP ≠ 0. T1 gives α_j near x1 with
P(x,α_j x)=0, distinct near x1, so the roots of P(x,·) are exactly α_j(x) (degree e).
The points (x,α_j x) are regular points of X (equation P∘φ^{-1}). For a connected ball N0
around x1 the graph of α_j lies in R and is connected: it is in C or disjoint from C.
(c) Density: if P(x0,a0)=0, x0∈B, and x→x0 in B', then min_i|a0-a_i(x)|^e ≤ |P(x,a0)| → 0.
So points of X over B' are dense in X over B (and they are regular).

## 3. Components
C component of R. For x∈B' let Q(x,w) = ∏_{a root of P(x,·), φ(x,a)∈C} (w-a). By (b),
Q = ∏_{j∈J}(w-α_j x) near (x1,w), J constant: holomorphic on B'×ℂ, locally bounded near every
point of B×ℂ. Riemann extension in E'×ℂ along {δ(x)=0}: Q holomorphic on B×ℂ.
(Simplification of the plan: no coefficients, no number of sheets.)
For x∈B, |w|<ρ: Q(x,w)=0 ⇔ φ(x,w) ∈ closure C.
⇒: otherwise roots of Q(x',·), x'∈B' near x, stay at distance ≥ ε from w, so |Q(x',w)| ≥
min(ε,1)^e, hence |Q(x,w)| > 0 by continuity.
⇐: φ(x,w)=lim y_n, y_n∈C in the box. C is open in X (T2) and points over B' are dense in X
(c): so we may take y_n over B'. Then Q(y_n)=0; continuity.
Q is not identically zero on any open set: at a point with δ≠0 it is a polynomial product in w.

## 4. irreducibleComponents_spec
Y = Ω∩closure C.
Local equation: at p∈Ω\X, f=1 on a neighbourhood missing X; at p∈X, Q∘φ^{-1} on φ(box). So
Y is a hypersurface.
Local finiteness: at p∈X with box V. If Y meets V then C meets V, so (openness, density) C has
a point over B'; by (a) applied to the indicator of "some root over x lies in C", C contains
φ(x1,a) for a fixed x1∈B' and a root a of P(x1,·). Finitely many a, and C is the component of
φ(x1,a). At p∉X the neighbourhood meets no Y (Y ⊆ X).
Union: Y ⊆ X (X closed in Ω). y∈X: y is a limit of regular points in V (c); they lie in the
finitely many C's meeting V; so y is in the closure of one of them.
Irreducible: C ⊆ R(Y) ⊆ closure C. First inclusion: y∈C, near y X∩V ⊆ C ⊆ Y ⊆ X, so the
equation of X is one of Y. So R(Y) is connected, nonempty, dense in Y.

## 5. Quotients (used twice)
W = {x∈B', |w|<ρ}. g, D holomorphic on {x∈B, |w|<ρ}; the zeros of D there have |w| < ρ/2 (so D(x,·) ≢ 0
for every x∈B); at each point of W, g = k D with k holomorphic. Then the k glue: g = F D on W. For x in the
closed ball of radius r/2 and |w| = 3ρ/4, g/D is continuous, so |F| ≤ K there if x∈B'; by the maximum
principle in w also inside. Hence F extends (Riemann) to G holomorphic on the smaller box, and g = G D
there by continuity.

(5a) Q is a reduced equation of Y at p. g holomorphic at p vanishing on Y near p; choose the
box inside its domain (all the roots of P(x,·) tend to 0 as x → 0, so a smaller box has the same P and Q). At a point of W with Q=0: Q = (w-α x)·unit, g vanishes on w=α x, so
g = (w-α x) k (Weierstrass division by a degree one germ). Apply 5. So g = G Q. It is needed to compare
with the given reduced equations f_Y.

## 6. Multiplicities (Cousin datum, X = zero set, a hypersurface: on U_i, X = {f_i=0})
Smooth divisor lemma: f holomorphic with f=0 ⇔ w=α(x) near (x1,α x1) ⇒ f = h (w-α x)^m,
h≠0, m≥1. Proof: Weierstrass preparation of f(x,w+α x): the roots of the Weierstrass
polynomial of degree m are all 0, so it is w^m. (No induction.)
So at y∈R with any regular equation g: f_i = h g^m (g and w-α x differ by a unit: smooth
divisor lemma applied to g gives g = h' (w-α)^k and dg≠0 gives k=1).
m is unique (orders along a line), independent of g and i (f_i = unit f_j), and the same at
nearby points of R. So it is constant on each C: m_C ≥ 1. If Ω∩cl C = Ω∩cl C' then C=C'
(C closed in R). So m_Y := m_C.

## 7. exists_isDivisor
IsDivisor: from 4 and m ≥ 1. For U_i: holomorphy and zeros clear.
order: z∈Y in no other component: near z, X = Y (local finiteness, closedness), so g is a
regular equation of X, z∈R and its component C' gives a component through z, i.e. Y. By 6.
local_form at p∈U_i: p∉X: s=∅, h=f_i. p∈X: take the box inside U_i and missing all components
not through p. D = ∏_{Y∈s} Q_Y^{m_Y}. On W: zeros of D = zeros of P(x,·); at such a point
exactly one Q_Y vanishes, simply, Q_Y = (w-α)·unit, and f_i = h (w-α)^{m_Y}. So f_i = k D and
D = k' f_i with k, k' holomorphic: F and 1/F exist. Zeros of f_i and of D have |w|<ρ/2, so
both F and 1/F are bounded on the circle. By 5: f_i = G D, D = H f_i, GH=1. So G(p)≠0.
By 5a, Q_Y∘φ^{-1} and f_Y are both reduced equations of Y at p: they divide each other, the
quotient is a unit (Q_Y ≢ 0 near p). So f_i = unit·∏ f_Y^{m_Y}. ∎

## Corrections to the sketch in `M50_GeneralData.md`
1. (c): {Q=0} = closure C needs that C is relatively open in X (T2) and density (a) for C,
   not only for Q.
2. The local form needs that the Q_Y are reduced equations at p (5a), and the maximum
   principle in w for the bound of the quotient (Riemann alone does not give boundedness).
