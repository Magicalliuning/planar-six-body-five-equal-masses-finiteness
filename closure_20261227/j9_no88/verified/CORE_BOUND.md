# A uniform energy gap for the isolated complex core

This strengthens the [positive-point proposition](FIRST_LIMIT.md). It has no hypothesis about an arc or the value of the energy of a six-body curve. The final step uses the existing interval certificates. The new part proves a uniform bound at the large-energy end without assuming any upper bound on the energy.

## Statement

Fix \(\mu>0\). Use the normalization and signed distances of [TORQUE.md](TORQUE.md). Take any complex four-body central configuration with core masses \((m,1,1,1)\), with no zero distance, and take a two-body central configuration for the exterior masses. In A let \(m=\mu\) and the pair be \((1,1)\). In B let \(m=1\) and the pair be \((1,\mu)\). Centred core coordinates are \(Z,W\), independent complex columns.

In A suppose \(W_i\ne0\) and the first crossed torque holds, namely
\(\sum_i m_i\rho_i/\sqrt{W_i}=0\) for some fourth roots of unity \(\rho_i\). In B no crossed torque hypothesis is necessary. Let
\[
 d_{ij}=(m+3)^{1/3}\delta_{ij},\quad b_{ij}=\frac{m_i m_j}{m+1},\quad
 E=\sum_{i<j\in K} b_{ij}d_{ij},\qquad
 L(\mu)=\frac{5\mu+10}{(\mu+5)^{1/3}}.
\]
Here and below positive real fractional powers of positive masses are used. The six core distances may be complex with independent signs. Then
\[
 \begin{array}{ll}
 \mathrm A:&
 |E|<\Lambda(m)=
 5+\dfrac{5-\dfrac{10(m+2)}{3(m+3)}-\sqrt[3]{(m+3)/2}}{m+1}
 <20/3,\\[4pt]
 \mathrm B:& |E|<23/5 .
 \end{array}
\]
In A one also has \(|E|<49/10\) for \(m\ge8\). Consequently for any of the three permissible phases of the exterior distance, the sum of the seven internal potential terms satisfies
\[
 \boxed{\left|U_* \right|=
 \left|\frac{m+1}{(m+3)^{1/3}}E+
     m_5m_6\delta_{56}\right|< L(\mu).}
\]
Thus even an isolated complex core passing the first torque cannot attain the energy of *any* normalized positive six-body central configuration with these masses. The assertion allows singular core linearizations. It does not assert emptiness of the unrestricted first- and second-order complex ideal.

## 1. Reduction to a large-energy calculation

For complex affine-collinear cores and noncollinear cores with zero stress or a zero star, the hand bounds in [ENERGY.md](ENERGY.md) §8 are \(107/27\) and \(31/9\). For B, §§3–7 exclude \(|E|\ge23/5\) on the remaining support. No upper bound was used there. For A, the main trees in §§4–7 exclude
\[
 \Lambda(m)\le |E|\le252 .
\]
Indeed, on \(0<m\le8\) the numerator of the correction to 5 is positive and decreasing. At the right endpoint this follows from \(5-100/33>\sqrt[3]{11/2}\). The program uses the lower endpoint of the bound obtained by substituting the upper endpoint of the mass interval, when that endpoint is below 8. In all other cases it uses \(49/10\), a valid lower bound on \(\Lambda(m)\) since
\[
 \frac53+\frac{m+1}{10}>\sqrt[3]{(m+3)/2}.
\]
Cubing gives a polynomial with all positive coefficients. For \(m\ge8\) the program never strengthens \(49/10\), hence also the second assertion for this range. For the upper bound on \(\Lambda\), the correction numerator is at most \(5-20/9-\sqrt[3]{3/2}<5/3\). In particular a proof that \(|E|<16\) without an a priori bound completes the argument.

The convexity estimate of [ENERGY.md](ENERGY.md) §1 gives
\[
 \Lambda(m)<
 \frac{5(m+2)((m+3)/(m+5))^{1/3}-((m+3)/2)^{1/3}}{m+1}
\]
by strict convexity of \((1+x)^{-1/3}\) at \(x=2/(m+3)>0\). In B the corresponding threshold in §3 exceeds \(23/5\). In both cases \(|\delta_{56}|=(m_5+m_6)^{-1/3}\), so the triangle inequality proves the boxed inequality. On a positive-point curve, the constant total energy equals \(U_*\) at the proposed limit and is at least \(L(\mu)\) at a positive point. Only this last application uses a curve.

## 2. A closed cover for \(|E|\ge16\)

Use the stress notation of [ENERGY.md](ENERGY.md) §§2 and 4. In particular
\[
 1-d_{ij}^3=u_i u_j,\quad S_{ij}=|u_i u_j|,\quad
 R_{ij}=d_{ij}^{-2},\quad K_{ij}=b_{ij}(R_{ij}-d_{ij}),\quad
 w_i=m_i u_i/|u_1|.
\]
We have \(\sum w_i=0,\ \sum_{j\ne i} K_{ij}=Cw_i,\ \sum K_{ij}=0\). Let
\[
 k_{ij}=t|K_{ij}|,\quad c=t|C|,\quad
 D_{ij}=t b_{ij}|d_{ij}|,\qquad B_{ij}=t b_{ij}|R_{ij}|.
\]
Here \(D\) denotes a nonnegative modulus, not a signed cube. Write \(\alpha=m/(1+m),\ \beta=1/(1+m)\). Recall \(0<p,q,x,y\le1,\ \max(x,y)=1\) and the edge order \(01,02,03,12,13,23\). Then
\[
 g_{ij}=t b_{ij}S_{ij}^{1/3},\qquad
 g=(x,xp,xpq,y,yq,ypq),\qquad (|w_i|)=(r,1,p^3,p^3q^3).
\]
Under the assumption \(|E|\ge16\), the bound \(|E|\le3+6/t\) forces \(t\le6/13<1/2\). There is an anchor with \(|1-u_i u_j|\le1/2\), since otherwise \(|E|\le3\cdot 2^{2/3}\) by the second energy expression. This gives exactly the 24 initial boxes of §4 with \(0\le t\le1/2\) instead of 4. Endpoints at zero are included. The program starts afresh from these boxes with no supplied cuts. It uses 16 as the lower bound throughout. It omits the entire cap on individual \(D_{ij},B_{ij}\) derived from \(252t\).

There are two additional deductions. First, in an ordering \(|L_i|\le|L_j|\le|L_k|\) at a pivot \(v\), let \(L_i=W_i-W_v,\ A_i=|R_{iv}|,\ P_{ij}=|R_{ij}|\). Section 6 of ENERGY.md shows
\[
 \max(0,P_{ij}-A_i-2A_j)
 \le A_i|L_j/L_i|\le P_{ij}+A_i+2A_j .
\]
Divide these bounds by the corresponding bounds with \(j\) replaced by \(k\) to enclose \(|L_j/L_k|\). This cancels a potentially tiny \(A_i\) before interval evaluation. A zero lower denominator leaves the upper bound infinite. The second deduction is the next lemma, recorded as leaf 11.

## 3. The large-mass corner

Suppose
\[
 m\ge100,\quad x=1,\quad p,y,t\le1/32,\quad S_{12},S_{13}\ge8 .
\]
These inequalities contradict the first torque.

**Stress rows.** We have \(0.99<r<1.01,\ S_{01}=(t\alpha)^{-3}\). Using \(k_{ij}=g_{ij}(S_{ij}/|1-u_i u_j|)^{2/3}\), we obtain
\[
 0.99<k_{01}<1.01,\qquad k_{12},k_{13}<1/25,\qquad c<11/10 .
\]
The last bound follows from row 1. The complementary-edge identity gives
\[
 |k_{23}-k_{01}|\le c|w_0+w_1|\le2cp^3<1/100 .
\]
Thus \(0.98<k_{23}<1.02\). Rows 2 and 3 give \(|k_{0i}-k_{23}|\le cp^3+1/25<1/20\) for \(i=2,3\). On the three edges \(02,03,23\), \(D_{ij}\le tb_{ij}+g_{ij}\le1/16\), so \(|B_{ij}-k_{ij}|\le D_{ij}\) implies \(3/4<B_{ij}<5/4\). It follows that
\[
 0.99<S_{ij}<1.01,\qquad
 \tfrac12 t^{3/2}<|d_{0i}|^3<2t^{3/2},\qquad
 |d_{23}|^3<t^{3/2}/100 .
\]
Indeed \(|d_{ij}|^3=(tb_{ij}/B_{ij})^{3/2}\), with \(\alpha\ge100/101,\ \beta\le1/101\). In particular \(|u_0|^2=S_{02} S_{03}/S_{23}\in(0.9,1.1)\) and \(m=rS_{01}/|u_0|^2>1/(2t^3)\).

**Coordinate scales.** The three edges at 1 have \(0.9t^{-3}<S_{1j}<1.2t^{-3}\), since for \(\{i,k\}=\{2,3\}\) the ratio \(S_{1i}/S_{01}\) is \(S_{23}/S_{0k}\). Hence
\[
 t^2/2<|R_{1j}|<2t^2,\quad
 3/(4t)<|R_{0i}|<2/t,\quad |R_{23}|>3/(8t^4).
\]
Set \(L_j=W_j-W_1\), scaling the \(W\) column so \(L_0=1\). The two-coordinate products \(R\) can be kept unchanged by inverse scaling in the other column. For \(i=2,3\), the ratio bound in §2 applied in either order to \(0,i\) gives
\[
 t^3/5<\min(|L_i|,1/|L_i|)<3t^3.
\]
For \(2,3\) it gives \(\min(|L_2/L_3|,|L_3/L_2|)<6t^6<1/15\). If both \(|L_i|\) were on the same side of 1, this last minimum would exceed \(1/15\). Thus one index \(i\) has \(|L_i|<3t^3\), the other \(k\) has \(|L_k|>1/(3t^3)\).

**First torque.** Eliminate \(L_k\) using the two centring relations as in ENERGY.md §6. Then
\[
 W_1=\frac{m(u_0-u_k)+(u_i-u_k)L_i}{(m+3)u_k},\qquad
 \frac{|u_0-u_k|}{|u_k|}=\frac{|d_{0i}^3-d_{ik}^3|}{S_{ik}},\quad
 \frac{|u_i-u_k|}{|u_k|}\le\frac{|d_{0i}|^3+|d_{0k}|^3}{S_{0k}} .
\]
The first ratio divided by \(t^{3/2}\) lies between \(49/101\) and \(201/99\), and the second divided by \(t^{3/2}\) is at most \(400/99\). In particular
\[
 \tfrac13 t^{3/2}<|W_1|<3t^{3/2},\qquad |W_0|<2,\qquad
 \min_{j=1,2,3}|W_j|>t^{3/2}/4.
\]
For example, the lower bound at 1 uses \(100\cdot49/(103\cdot101)-3(1/32)^3(400/99)/103>1/3\). For the small shift use \(3t^{3/2}<1/12\). The first torque would now require \(m<3\sqrt{8}t^{-3/4}<9t^{-3/4}\), contradicting \(m>1/(2t^3)\). No coordinate reality has been assumed.

## 4. Reproducible finite check

The [new verifier](cert/high_energy.py) uses integer interval endpoints and symbolic infinities. Its grid and elementary operations are shared with the independent verifier of the main proof. The test for a large term bounded by a multiple of \(t\) plus a sum of five other terms is absent. The two calls begin from the full boxes, without reading any subdivision tree or any energy value from disk. An inconclusive test leads to a closed bisection, never acceptance. Each run is limited to depth 72 and would fail if a region were unresolved.

| Grid | Initial boxes | Leaves | Maximum depth | Uses of the large-mass lemma |
|---|---:|---:|---:|---:|
| \(2^{-128}\) | 24 | 496 | 28 | 10 |
| \(2^{-160}\) | 24 | 492 | 28 | 10 |

Full [trees and rational margins](data/high_energy.json) are included. An integer leaf denotes a reason in [ENERGY.md](ENERGY.md) §7 or the large-mass lemma above. At a branch the four entries are the axis, integer cut on the grid, lower subtree and upper subtree. Raw volumes are recomputed before contractions. Each original box has volume \(3/8\). The two held-out primes \(1000000087,1000000123\) check the cleared identities, rational margins and raw volumes. Changing a term of the centring relation, exaggerating the lower bound on \(|W_1|\), moving a cut outside a box or omitting a chart is rejected. Use `bash REPLAY.sh high-energy` in the assigned work area. To verify the sharper conclusion for all energies, also replay the main A and B trees as described in [MINI.md](MINI.md).
