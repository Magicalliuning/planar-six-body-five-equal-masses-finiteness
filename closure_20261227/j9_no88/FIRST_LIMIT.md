# Diagram No. 88 on a positive-point curve

## Statement

Fix five masses equal to \(1\) and a sixth mass \(\mu>0\). Use two independent complex coordinates \(z,w\), one signed inverse distance \(\delta_{ij}\) for each unordered pair, and the normalization
\[
 z_i=\sum_{j\ne i}m_j\delta_{ij}^3(z_i-z_j),\qquad
 w_i=\sum_{j\ne i}m_j\delta_{ij}^3(w_i-w_j),\qquad
 \delta_{ij}^2(z_i-z_j)(w_i-w_j)=1.
\]
A positive point has \(w=\bar z\) and all \(\delta_{ij}>0\).

**Proposition.** An irreducible solution curve containing a nonconstant arc of positive points admits no branch at infinity with diagram No. 88, for either position of the exceptional mass, any labelling, and either choice of the two colours.

The notion of a positive-point first limit and the diagram label are those of the supplied local source `refs/2610.23329/Smale6-I-CT.tex` (definition near lines 52–60, order convention near line 1399, and the section beginning on line 2469). The argument below also excludes such a branch without imposing an extra pole requirement on the seven-products. It does not establish the classification of diagrams or any assertion about other diagrams.

## From the diagram to the chart

The local input is entry 88 of `data/diagrams_117.json`, reproduced as `cert/diagram88.json`. Its two six-by-six indicator matrices, including the diagonals, are
\[
 W_{\rm graph}=\operatorname{diag}(J_4,0_2),\qquad
 Z_{\rm graph}=\operatorname{diag}(0_4,J_2),
\]
where \(J_k\) has all entries 1. The stabilizer has \(4!2!=48\) elements. No colour exchange can stabilize a labelled diagram since the blocks have unequal sizes. Its two vertex orbits give precisely A and B. `cert/chart.py` checks all \(2\cdot 6!\) relabellings with colours, recovering 30 labelled graphs and these two mass placements. It also checks the cluster centre equations and the torque computed from each group by integer polynomial identities and two held-out fields. A deleted stroke and a doubled torque coefficient are rejected.

Use a colour exchange and a permutation to place the four \(w\)-circled vertices in a complete \(w\)-only core and the two \(z\)-circled vertices in an isolated \(z\)-only pair. A circle means a coordinate of order \(-2\). A stroke means the corresponding force term has order \(-2\). All other coordinates and force terms have strictly higher order. Write \(\epsilon\) for the order parameter. The mass-weighted sums of the original equations vanish by antisymmetry. Consequently the four nonzero core \(w\)-leads have weighted sum zero, as do the two nonzero pair \(z\)-leads. The latter two are different. The former four cannot all be equal.

For a core edge let \(\alpha,\beta\) be the orders of its \(z,w\) differences. The signed tie gives the \(w\)-force order \(-(3\alpha+\beta)/2\). Thus \(3\alpha+\beta=4\). If the two \(w\)-leads differ, \(\beta=-2\) and \(\alpha=2\). If two leads agree, choose a third lead different from them. The two edges to the third vertex already have \(\alpha=2\), so by taking a difference the original edge has \(\alpha\ge2\). Its \(\beta>-2\) contradicts the same stroke identity. This proves that **every** core edge has orders \((2,-2)\). The pair has orders \((-2,2)\) by the same calculation with the colours reversed. All seven internal inverse distances are units in the local series ring.

On every cross edge both differences have order \(-2\), the inverse distance has order \(2\), and either force has order \(4\). In particular no choice of signs can introduce a cross term into an internal leading equation. The difference of cluster centroids is \(O(\epsilon^4)\) in both coordinates, by summing the original force rows in each cluster. After centring the core, the respective leading coefficients of \(\epsilon^{-2}z\) and \(\epsilon^2 w\) therefore give a four-body central configuration with the same normalization. Call these coefficients \(Z,W\). All \(W_i\) are nonzero and all internal products of coordinate differences are nonzero. The other two leading coefficients give a two-body central configuration, so its limiting \(\delta^3\) is the reciprocal of its total mass. The parameter \(s\) of TORQUE.md has order \(2\) in \(\epsilon\). That calculation gives the exact first torque
\[
 \sum_{i\in K,\,a\in P}m_i m_a C_{ia}=0,
 \qquad C_{ia}^2=-1/(U_aW_i).
\]
In particular, when the exterior masses coincide, \(\sum m_i\rho_i/\sqrt{W_i}=0\) for some fourth roots of unity \(\rho_i\). Neither this argument nor the energy calculation below requires a simple core.

## Energy obstruction

Put \(U=\sum_{i<j}m_i m_j\delta_{ij}\), \(I=\sum m_i z_iw_i\). Pairwise summation of the equations gives \(U=I\). Differentiating the signed ties along the curve gives \(2\,dU=-dI\). Hence the two functions equal the same constant \(c\). At a positive point the centre identity and weighted convexity give
\[
 (5\mu+10)(\mu+5)^{-1/3}\le c .
\]
Projection along a diameter and summation across each adjacent gap give the reverse bound with a factor of 25. Details and all numerical comparisons by rational inequalities are in ENERGY.md §§1–3.

Let \(m\) be the exceptional **core** mass, with \(m=\mu\) in A and \(m=1\) in B. For the four-body limits put \(d_{ij}=(m+3)^{1/3}\delta_{ij}\), \(b_{ij}=m_i m_j/(m+1)\), and \(E=\sum_{i<j\in K} b_{ij}d_{ij}\). By taking the limit of the same constant \(c\), using the vanishing of all cross terms and the known modulus of the exterior term, we obtain
\[
 49/10<|E|<252\quad\text{in A},\qquad 23/5<|E|\quad\text{in B}.
\]
All inequalities at the limit permit genuinely complex, independently signed distances.

* In the affine-collinear case, rotating and projecting the scalar position differences onto a real line gives an upper bound for \(|E|\) by a weighted sum of squared gaps. Each positive gap supplies a force inequality across its cut. Weighting these by the squared gaps gives \(|E|\le107/27\). The full proof in ENERGY.md §8 also gives \(|E|\le31/9\) when a noncollinear core has a zero stress star. These cases need no numerical subdivision.
* Otherwise the mass-weighted stress annihilates \(1,Z,W\), so it has rank one. It factors with \(1-d_{ij}^3=u_i u_j\), each \(u_i\ne0\) and \(\sum m_i u_i=0\). Its distance matrix satisfies \(R(m_i u_i)_i=\mathrm{const}\cdot\mathbf1\), where \(R_{ij}=d_{ij}^{-2}\) off the diagonal. Consequently \(E=\sum b_{ij}R_{ij}\) as well. The two bounds on the same \(|E|\), the stress identities, and, only at the mass extremes in A, the first torque, are incompatible by the closed interval certificates of ENERGY.md §§4–7.

For clarity, the finite part of the proof starts on 24 parameter boxes for A and 12 for B. Their union covers the entire unbounded mass range by using the smaller of \(m/(1+m)\) and \(1/(1+m)\) as a coordinate. No positive lower cutoff is put on any nonzero distance or mass. Each nonterminal record in a supplied tree specifies a dyadic cut into two closed intervals. The first verifier applies necessary interval inclusions and checks a contradiction at each terminal record. The second reuses only cut coordinates, works with different rounding and may refine a terminal region. The volume check is supplementary. In neither verification does a numerical tolerance decide when a residual is zero. The exact sign of a strict separation determines termination. Use `bash REPLAY.sh energy` in the specified Laptop WSL2 work directory for this proof, with `bash REPLAY.sh compact` also checking the torque identities and several independent algebraic checks.

The smaller archive described in MINI.md replays the core argument with Python integer arithmetic alone. It includes a second implementation of the polynomial and volume checks. PROJECTION.md gives a separate sharper upper bound. On the B asymmetric stratum, INVARIANT.md and FIRST_MASS.md give the exact non-reality and positive first-order mass results, respectively.

The alternatives exhaust the affine ranks and possible stress supports. This proves the proposition. The positive-point hypothesis enters through the bounds on \(c\), not through any reality assumption at infinity. The stronger algebraic exclusions for individual strata in the accompanying notes have separate proofs and are unnecessary for this proposition.
