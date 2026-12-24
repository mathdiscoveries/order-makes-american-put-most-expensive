# Proof of the consecutive comparison theorem

> This package omits the external script described here.

The key comparison tracks sums over the highest ranks of **one** draw. We keep its rank fixed while working backwards through all the steps between the two laws being exchanged. This allows consecutive labels in the proposed order to be exchanged even when they occupy distant dates in a competing order.

## 1. The stopping recursion

For a given schedule let \(V_t(y)\) be the value at date \(t\) with stock \(y>0\). Independence gives the same future draws after every history with this stock. Backwards induction on the finite tree gives
\[
 V_T(y)=(k_T-y)^+,\qquad
 V_t(y)=\max\{(k_t-y)^+,\mathbb E V_{t+1}(yX_{t+1})\}.
\]
Indeed, a holder who continues can attain the next optimal value on each branch, and stopping or continuing according to this maximum attains the supremum. These formulas also define the functions at all other positive stock levels. In particular \(V_0(s)=P(L;s,k)\).

Set \(d_t=k_t-k_{t+1}\) for \(0\le t<T\) and \(Z_t(y)=V_t(y)-(k_t-y)\). Since continuation has nonnegative value, the first argument of the maximum may be replaced by \(k_t-y\). Using \(\mathbb E X_{t+1}=1\) now gives
\[
 Z_T(y)=(y-k_T)^+,\qquad
 Z_t(y)=\big(\mathbb E Z_{t+1}(yX_{t+1})-d_t\big)^+. \tag{1}
\]
These functions are nondecreasing, convex and piecewise linear with finitely many pieces. This follows inductively by positive scaling of the argument, finite averaging and taking a maximum with zero after a constant shift. Each step in (1) also preserves pointwise inequalities between two future value functions for the same law and drop. When comparing schedules at the same strikes and spot, the difference in \(Z_0\) is exactly the price difference.

## 2. Two finite sum identities

For a vector or multiset \(D\) of length \(N\), use the top sums \(S_h\) of the statement. For every real \(c\),
\[
 \sum_{x\in D}(x-c)^+=\max_{0\le h\le N}\{S_h(D)-hc\}. \tag{2}
\]
In decreasing order the positive terms form an initial segment, proving the identity including ties. The maximum is attained at \(h=m\) when \(c\) is the \(m\)-th largest entry.

Thus if two positive multisets \(D,E\) of equal size satisfy \(S_h(D)\ge S_h(E)\) for all \(h\), then
\[
 \sum_{x\in D} f(x)\ge \sum_{x\in E} f(x) \tag{3}
\]
for any nondecreasing convex piecewise linear \(f\) with finitely many pieces on \((0,\infty)\). Indeed, write it as a constant plus its initial slope times \(x\) plus a sum of \((x-c)^+\) weighted by the changes of slope at the breakpoints. This representation matches the initial piece and every successive slope. All these coefficients apart from the constant are nonnegative. Use the full sum for the linear term and (2) for each hinge.

For a nondecreasing vector \(u=(u_1,\ldots,u_n)\), the top sums are the sums of its last coordinates. For \(0\le q\le n\),
\[
 S_q\big(((u_i-d)^+)_{i=1}^n\big)
 =\max_{0\le h\le q}\{S_h(u)-hd\}. \tag{4}
\]
This is (2) on the last \(q\) coordinates. In particular, applying the same shifted positive part to two ordered vectors preserves all their top-sum inequalities. Coordinatewise averaging of ordered vectors with common weights also preserves these inequalities because each top sum uses a fixed set of indices.

## 3. Exchange across any intervening laws

Suppose \(A\succeq B\). Compare two schedules, denoted by \(+\) and \(-\), equal except for steps \(r<u\). At these steps they have \(A,B\) and \(B,A\), respectively. Fix any strikes. After step \(u\) the transformed value function \(F=Z_u^+=Z_u^-\) is common, where the superscripts denote schedules.

For any \(x>0\), form the ordered vectors
\[
 v_i(x)=\frac1n\sum_{\ell=1}^n F(xa_i b_\ell),\qquad
 w_i(x)=\frac1n\sum_{\ell=1}^n F(xb_i a_\ell).
\]
Their monotonicity in \(i\) follows from that of \(F\). For a cut \(1\le j<n\), sum over \(i>j\). In the difference the square \(i,\ell>j\) cancels by interchanging indices, leaving
\[
 n\big(S_{n-j}(v(x))-S_{n-j}(w(x))\big)
 =\sum_{z\in D_j(A,B)}F(xz)-\sum_{z\in D_j(B,A)}F(xz)\ge0
\]
by (3). The full sums agree by the same symmetry on the whole square, and the empty sums vanish. Applying (4) with \(d_{u-1}\) and using (1) proves the top-sum inequalities for
\[
 (Z_{u-1}^+(xa_i))_{i=1}^n
 \quad\text{and}\quad
 (Z_{u-1}^-(xb_i))_{i=1}^n.
\]

We claim the same inequalities hold at every date \(t\) from \(u-1\) down to \(r\), for every \(x>0\). Given them at \(t+1\), with \(r\le t<u-1\), substitute \(xX_{t+1}\) for \(x\) and average over the common intervening law. The vectors are ordered for every outcome, so the inequalities persist under this averaging and then under (4) with \(d_t\). This proves the induction by (1). When \(u=r+1\) the initial comparison already gives the claim at \(r\).

At \(r\) take the full sums and divide by \(n\), averaging over the draw at step \(r\). Applying the shifted positive part for \(d_{r-1}\) yields \(Z_{r-1}^+(x)\ge Z_{r-1}^-(x)\) for every \(x>0\). The common prefix propagates this inequality to date zero. We have proved that putting \(A\) earlier and \(B\) later weakly increases the price. The indices here are only summation indices, so no holder needs to distinguish between ranks with identical draws.

## 4. Sorting by consecutive labels

Assume assertion 3. Give each occurrence its original label \(1,\ldots,T\), including repeated laws. In any ordering other than the identity there is an \(i\) for which label \(i+1\) occurs before \(i\), since otherwise the positions would be strictly increasing. Exchange those two labels. Section 3 shows that the price weakly increases. The inversion count drops by one. Indeed, the inversion of this pair disappears and each other label is smaller than both or larger than both, so its total number of inversions with the pair is unchanged. Iteration reaches the identity and proves assertion 1.

Likewise, unless the order is the reverse, some label \(i\) precedes \(i+1\). Exchanging them weakly decreases the price by Section 3 and increases the inversion count by one. This count is bounded by \(T(T-1)/2\), so the procedure reaches the reverse and proves assertion 2. Neither procedure invokes a comparison between nonconsecutive labels.

## 5. A strict witness for every failed cut

Suppose \(D=D_j(A,B)\) and \(E=D_j(B,A)\) satisfy \(S_m(E)-S_m(D)=\delta>0\). Choose \(K>0\) equal to the \(m\)-th largest entry of \(D\). By (2),
\[
 \sum_{z\in E}(z-K)^+-\sum_{z\in D}(z-K)^+
 \ge (S_m(E)-mK)-(S_m(D)-mK)=\delta. \tag{5}
\]
Define
\[
 f_i(y)=\frac1n\sum_\ell(ya_i b_\ell-K)^+,\qquad
 g_i(y)=\frac1n\sum_\ell(yb_i a_\ell-K)^+,
 \qquad d=f_j(1).
\]
Here and below an unrestricted rank runs from 1 to \(n\). The same upper-square cancellation as before and (5) imply
\[
 \sum_{i>j}(g_i(1)-f_i(1))\ge\delta/n.
\]
Let
\[
 H(y)=\frac1n\sum_i(f_i(y)-d)^+,\qquad
 G(y)=\frac1n\sum_i(g_i(y)-d)^+.
\]
Since \(f_i(1)\) is nondecreasing in \(i\), we have \(nH(1)=\sum_{i>j}(f_i(1)-d)\), including ties. Meanwhile \(nG(1)\ge\sum_{i>j}(g_i(1)-d)\). Subtraction gives
\[
 G(1)-H(1)\ge\delta/n^2. \tag{6}
\]

Now insert the pair at steps \(r,r+1\) between the prescribed lists \(U,W\). Use the following strikes for both orders.
* Set \(k_{r+1}=K\). If \(W\) is nonempty, let \(\rho=\prod_{J\in W}\min J\) and set all strikes from \(r+2\) through \(T\) equal to \(\varepsilon=K\rho/2\). Each minimum is in \((0,1]\), so \(0<\varepsilon<K\).
* Set \(k_r=K+d\) and \(k_t=K+d+H(1)\) for every \(0\le t\le r-1\).

These strikes are positive and nonincreasing with at most three strict drops. At time \(r+1\) they give exactly
\[
 Z_{r+1}(y)=(y-K)^+ \quad(y>0). \tag{7}
\]
For an empty suffix this is the terminal condition. Otherwise let \(R\) be the product of all suffix draws. It has mean one and \(R\ge\rho\). Since all drops after date \(r+1\) vanish, repeated application of (1) gives
\[
 Z_{r+1}(y)=\big(\mathbb E(yR-\varepsilon)^+-(K-\varepsilon)\big)^+.
\]
For \(y\ge K\) every \(yR\ge\varepsilon\), so this equals \(y-K\). For smaller \(y\) it vanishes by monotonicity and its value at \(K\). This proves (7).

Consequently, (1) gives the date \(r-1\) functions for orders \(A,B\) and \(B,A\) as
\[
 (H(y)-H(1))^+ \quad\text{and}\quad (G(y)-H(1))^+,
\]
respectively. Set \(s=1/\prod_{J\in U}\max J\). The stock entering the pair is at most one. It equals one with probability at least \(n^{-(r-1)}\) by drawing a maximal entry at each prefix step, also valid for the empty prefix. The first function vanishes on all these reachable stocks by monotonicity of \(H\). The second is nonnegative everywhere and at least \(\delta/n^2\) at one by (6). All earlier drops vanish, so (1) simply averages these functions back to date zero. This proves the claimed gap of at least \(\delta/n^{r+1}\). All choices are rational for rational data.

If assertion 3 fails at \(A=L_i,B=L_{i+1}\), take the original prefix and suffix. The witness makes the swapped order strictly dearer, contradicting assertion 1. Separately, take the prefix and suffix surrounding \(B,A\) in the reversed list. The witness now makes the reverse strictly dearer than the order with \(A,B\) in those positions, contradicting assertion 2. The two witnesses may use different spots and strikes. This proves both converses.

## 6. Existence and uniqueness

If \(A\succeq B\), put \(p_j=\sum_{i\le j}a_i\) and \(q_j=\sum_{i\le j}b_i\). Using all \(j(n-j)\) terms in the cut gives
\[
 0\le (n-p_j)q_j-(n-q_j)p_j=n(q_j-p_j).
\]
Thus all top sums of \(A\) dominate those of \(B\), with equal totals. By (2) the function
\(C(c)=\sum_i(a_i-c)^+-\sum_i(b_i-c)^+\) is nonnegative. If it vanishes on \([0,\infty)\), its right derivatives give equal counts above each threshold, forcing identical sorted lists. Otherwise continuity gives strictly positive integral, and
\[
 2\int_0^\infty C(c)\,dc=\sum_i a_i^2-\sum_i b_i^2>0.
\]
Hence variance decreases strictly along a passing comparison of distinct laws. Every universal maximizer must therefore be sorted by nonincreasing variance, and any block of equal variances in it consists of identical laws. The equivalence already proved shows that checking any such sorting decides existence and gives the unique maximizing order up to identical occurrences. Reversing the equivalence gives the corresponding minimum and uniqueness.

## 7. Exact examples and verification

Here are two examples where none of the comparisons between more distant labels can be used for sorting. The rows in each display are in the proposed maximizing order. The first display is the triple from the question.
\[
 \begin{pmatrix} A\\B\\C\end{pmatrix}
 =\frac1{30}\begin{pmatrix}
 19&28&31&31&41\\25&26&29&32&38\\26&27&27&35&35
 \end{pmatrix},
 \qquad
 \begin{pmatrix} D\\E\\F\\G\end{pmatrix}
 =\frac5{58}\begin{pmatrix}
 1&8&8&8&33\\3&7&8&13&27\\4&6&11&16&21\\5&5&14&17&17
 \end{pmatrix}.
\]
For each pair in forward order, the table gives the minimum over all cuts and positive ranks of the left top sum minus the right top sum, **before** multiplying the rows by their displayed common factor. To obtain the margin for the normalized laws, multiply by the square of that factor.

| Pairs in order | Minimum margins in that order |
|---|---|
| \(AB, AC, BC\) | \(2,-13,0\) |
| \(DE, DF, DG, EF, EG, FG\) | \(2,-6,-14,0,-1,0\) |

Every reverse comparison fails already at the full sum for cut 1, since the first entries in each display strictly increase down the rows. For example, for \(A,C\) at cut 3 the descending product lists before normalization are
\[
 (1107,1107,1066,837,837,806),\qquad
 (1085,1085,980,980,665,665).
\]
At rank 4 the deficit is \(13/900\) after normalization. With empty prefix and suffix, Section 5 gives \(s=1\), \(K=837/900\), \(d=496/4500\), \(H(1)=1469/22500\). The price of \(C,A\) exceeds that of \(A,C\) by exactly \(13/22500\), attaining the bound in this instance.

For a pricing check, take \(s=k_T=1\). For the displayed schedule, at each interior date in backward order choose \(k_t=1+\mathbb E V_{t+1}(X_{t+1})\), giving indifference at stock level one, and set \(k_0=k_1\). Keep this strike path fixed when permuting. For the triple the path is
\[
 (1252/1125,1252/1125,16/15,1).
\]
The prices in order \(ABC,ACB,BAC,BCA,CAB,CBA\) are
\[
 \left(\frac{6317}{37500},\frac{2261}{13500},\frac{55813}{337500},
 \frac{54047}{337500},\frac{9169}{56250},\frac{8869}{56250}\right).
\]
For the four rows the path is
\[
 (20064911/12194500,20064911/12194500,1198/841,178/145,1).
\]
All 24 prices are distinct, with maximum \(3292747361/3536405000\) at \(DEFG\) and minimum \(2835989113/3536405000\) at \(GFED\).

The accompanying the external script recomputes these finite examples using rational arithmetic. It compares the original stopping recursion with (1) for every permutation, also testing constant strikes and ties along an attainable history. For \(n=2,3,4\) it enumerates all ordered pairs of mean-one laws whose entries are positive multiples of \(1/3\). Each strictly violated cut and rank is tested both on the pair alone and with one prefix and one suffix law. Sections 1–6 prove the theorem independently of these checks.
