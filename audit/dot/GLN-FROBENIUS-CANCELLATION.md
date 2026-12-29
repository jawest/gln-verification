# Why nearly opposite Frobenius marks cancel

*Draft geometric supplement to §5 of the [de Rham size chapter](GLN-DE-RHAM-SIZE.md). Upstream source [constantterm/gln@9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). This chapter reconstructs the cancellation argument and identifies the underlying geometric inputs that still require independent exposition.*

## 1. The problem

The preceding chapter reduced polynomial bounds for Frobenius traces to a property called `Rep.HasCurves`.

One of its most important ingredients is a cancellation statement. Two pieces of finite-level information become nearly opposite when one is transported by a power of Frobenius. The proof needs to show that this opposition has consequences across two different ranges of primes.

The difficulty is that the hypothesis concerns a single prime $q$ and a single Frobenius element above it. The conclusion concerns averages over many other primes.

The mechanism connecting these statements is geometric. The source constructs simultaneous section conditions on two intervals, compares their reductions at $q$, and uses a Riemann–Roch limit to convert the resulting dimension estimate into a bound for an averaged filtration.

The proof has the following structure.

```text
Near opposition after Frobenius transport
                |
      Uniform truncation of marks
                |
   Two separated logarithmic intervals
                |
    Reduction at the chosen place of q
                |
   Bound on simultaneous section spaces
                |
       Riemann–Roch limit
                |
   Small norm of the combined centre
                |
      Cancellation inequality
```

The principal theorem is [`exists_cancels`, Cancellation/Main.lean:107–176](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Cancellation/Main.lean#L107-L176).

There is an important distinction from the companion Bézout argument. The cancellation theorem itself requires no small-cost hypothesis on the marks. Its geometric input is the availability of suitable curves with zero loss at the chosen unramified prime. Small-cost approximation enters the other branch of `HasCurves`.

## 2. The precise assertion

Let $F/\mathbf Q$ be a finite Galois extension, with
$$
K=\operatorname{Gal}(F/\mathbf Q).
$$

Work in a place model $V$ for $F$, with the source's ground and register structures. Let $\Omega$ be a finite nonempty set with a $K$-action
$$
\sigma:K\longrightarrow\operatorname{Perm}(\Omega).
$$

A mark $x$ is one of the special information or complementary-information points in the geometric space associated with $\Omega$. Write $g_*x$ for relabelling by $\sigma(g)$.

The source uses a cone addition, written $\mathbin{\dot+}$ here. Its ordinary Euclidean analogue is vector addition.

The theorem has the following quantifier order:
$$
\forall\varepsilon>0,\quad
\exists\delta>0,\quad
\forall\text{ admissible models and actions},
$$
followed by all the choices below.

Choose

- a prime $q$ unramified in $F$,
- a place $v$ above $q$, with associated group element $g$,
- an integer $j\geq1$,
- two marks $x,x'$,
- a real number $T>0$.

Assume
$$
\|x\|\leq T,\qquad \|x'\|\leq T,
$$
and
$$
\left\|(g^j)_*x\mathbin{\dot+}x'\right\|
\leq\delta T.
$$

There is one additional geometric hypothesis, called `HasDisjointSheetsOver`. For each positive scale $d$, the model must admit a weak curve with zero loss at $q$.

Under these assumptions,
$$
\mathrm{Cancels}(\varepsilon T^2,q^j,x,x')
$$
holds.

The same $\delta$ works for every admissible field, finite action, prime, exponent, norm scale and pair of marks.

See [`Cancellation/Main.lean:18–20,107–113`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Cancellation/Main.lean#L18-L113).

### What is being cancelled?

For $w>0$, define a prime window
$$
W_w(X)=\{p\text{ prime}:X\leq p<e^wX\}.
$$

The weight of a finite set of primes is
$$
\operatorname{wt}(S)=\sum_{p\in S}\frac{\log p}{p}.
$$

The source's prime estimates give
$$
\operatorname{wt}(W_w(X))\longrightarrow w
$$
as $X\to\infty$.

See [`Traces/Model.lean:134–139`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Traces/Model.lean#L134-L139) and [`FiniteGeneration/Barycentres.lean:27–35`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Barycentres.lean#L27-L35).

Fix $b>0$. The first window is
$$
S=W_{1/4}(X),
$$
and the second is
$$
S'=W_{1/4}(X/q^j).
$$

Let $\eta_X$ denote the model's centre associated with the first mark and the first window, at scale $bX$.

The cancellation conclusion is that for every fixed $b>0$, for all sufficiently large $X$,
$$
\boxed{
\|\eta_X\|^2+
\operatorname{markTerms}(x',S',bX,\eta_X)
\leq\varepsilon T^2.
}
$$

The second term is a weighted pairing of the first centre with Frobenius translates of the second mark, evaluated at depths $bX/p$.

If the first centre has appreciable norm, the second term must be correspondingly negative.

This is the exact role of cancellation in the trace-generation argument. See [`FiniteGeneration/Defs.lean:12–23`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Defs.lean#L12-L23).

The eventual threshold in $X$ may depend on the fixed data and on $b$. The theorem provides no common effective threshold across all fields and levels.

## 3. A reduction to the norm of a single centre

The first simplification is to combine the two windows.

For a family $z_{p,k}$ of filtrations indexed by primes $p$ and group elements $k$, the source forms a centre using its barycentre operation, scaled by $1/A$, with local depths
$$
\frac A p V(p,k).
$$

Write
$$
C(S,A,z)
$$
for this centre.

For two families $z_k,z'_k$, define
$$
C_2(S,S',A,z,z')
$$
by using $z_k$ on $S$ and $z'_k$ on $S'$, then taking the centre over their union.

These constructions are defined in [`Barycentres.lean:18–25`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Barycentres.lean#L18-L25).

The windows are disjoint. Indeed,
$$
\frac{e^{1/4}X}{q^j}<X,
$$
because $q^j\geq2>e^{1/4}$.

For disjoint windows, the source proves
$$
\|\eta_X\|^2+
\operatorname{markTerms}(x',S',bX,\eta_X)
\leq
\langle\eta_X,C_2\rangle,
$$
where $C_2$ is the combined centre for the two families of relabelled marks.

This follows from a variational inequality satisfied by the first centre, together with additivity of the pairing terms over disjoint prime sets.

See [`Barycentres.lean:108–154`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Barycentres.lean#L108-L154).

For sufficiently large $X$, the union of the two windows has weight at most $1$, since its weight tends to $1/2$. The norm estimate for centres therefore gives
$$
\|\eta_X\|\leq T.
$$

Consequently, Cauchy–Schwarz reduces the entire problem to
$$
\boxed{\|C_2\|\leq\varepsilon T.}
$$

The remainder of the proof establishes this bound.

## 4. The bounded-filtration problem

A norm bound on a filtration controls its average squared size. It need not immediately provide a bound on every filtration level.

The geometric part of the proof works most naturally with uniformly bounded filtrations, so it first treats a strengthened version of the problem.

Let $R,\theta,\zeta$ satisfy
$$
\theta>0,\qquad
3\theta\leq2R,\qquad
R\zeta\leq\theta^2.
$$

Suppose $z_k,z'_k$ are families of filtrations indexed by $K$, satisfying for every $k$:

1. Both filtrations are bounded between the constant filtrations $-R$ and $R$.
2. Both satisfy the source's nonpositive-height condition `HtLE 0`.
3. Their means are at least $-\theta$.
4. They are nearly opposite after the prescribed group shift,
   $$
   \|z_{kg^j}\mathbin{\dot+}z'_k\|\leq\zeta.
   \]

For a real parameter $u$, define
$$
S_A(u)=W_{1/4}\left(\frac{A}{e^{u+1/4}}\right).
$$

The bounded-filtration theorem asserts that for sufficiently large $A$,
$$
\boxed{
\left\|C_2\bigl(S_A(u),S_A(u+j\log q),A,z,z'\bigr)\right\|^2
\leq10R\theta.
}
$$

This is [`eventually_norm_centre₂_sq_le`, Cancellation/Main.lean:49–102](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Cancellation/Main.lean#L49-L102).

The two windows differ in location by exactly the Frobenius factor $q^j$.

The parameters $R,\theta,\zeta$ have separate roles. The first controls the range of the filtrations. The second measures the permitted loss in their means. The third measures their failure to be opposite.

The inequality $R\zeta\leq\theta^2$ is what allows the opposition hypothesis to become a small-dimensionality statement.

## 5. Worked sublemma — from a small norm to a small filtration step

It is helpful to isolate one elementary calculation that drives the geometry.

Suppose $Z$ is a filtration of total mass $1$. For $s>0$, the source proves
$$
s\,\operatorname{val}(Z.\operatorname{step}(s))
\leq\|Z\|.
$$

Here `val` measures the normalized dimension or mass of a filtration subspace.

The ordinary finite-dimensional version follows immediately from the distribution of the filtration weights. Suppose those weights are $\lambda_i$, with masses $m_i\geq0$ and $\sum_i m_i=1$. Then
$$
s\sum_{\lambda_i\geq s}m_i
\leq\sum_{\lambda_i\geq s}m_i|\lambda_i|
\leq\sum_i m_i|\lambda_i|.
$$

By Cauchy–Schwarz,
$$
\sum_i m_i|\lambda_i|
\leq
\left(\sum_i m_i\lambda_i^2\right)^{1/2}
\left(\sum_i m_i\right)^{1/2}
=\|Z\|.
$$

The source establishes the corresponding inequality in its more general metric-lattice setting through a relative-value estimate and a filtration version of Markov's inequality.

See [`Cancellation/Main.lean:26–40`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Cancellation/Main.lean#L26-L40).

Now apply this inequality with
$$
Z=z_{kg^j}\mathbin{\dot+}z'_k,\qquad s=\theta.
$$

Near opposition gives
$$
\operatorname{val}(Z.\operatorname{step}(\theta))
\leq\frac{\zeta}{\theta}
\leq\frac{\theta}{R}.
$$

Thus the fraction of the filtration remaining above the positive threshold $\theta$ is at most $\theta/R$.

This is the numerical estimate that will enter the section-space calculation.

### Why the proof translates both filtrations

The section argument needs nonpositive filtrations. Translate both families downward by $R$:
$$
y_\kappa=z_{\kappa^{-1}}-R,\qquad
y'_\kappa=z'_{\kappa^{-1}}-R.
$$

These now lie between $-2R$ and $0$.

Set
$$
\tau=2R-3\theta,\qquad e=\frac{\theta}{R}.
$$

The section theorem asks for a bound on the filtration step at
$$
-(\tau+\theta)-\theta=-2R+\theta.
$$

Translating both arguments shifts their cone sum by $-2R$. The requested step is therefore exactly the step at $+\theta$ of the original sum.

The group indices also match:
$$
(g^j\kappa)^{-1}g^j=\kappa^{-1}.
$$

Consequently,
$$
\operatorname{val}
\left(
 (y_\kappa\mathbin{\dot+}y'_{g^j\kappa})
 .\operatorname{step}(-\tau-2\theta)
\right)
\leq e.
$$

Every constant in this calculation is visible in [`Cancellation/Main.lean:55–70`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Cancellation/Main.lean#L55-L70).

The choice $2R-3\theta$ leaves exactly the margin needed to reach a positive filtration step after undoing the translation.

## 6. The geometric argument — conditions on two intervals

We now come to the main geometric construction.

The source works with intervals of logarithmic length $1/4$,
$$
I=[u,u+1/4),\qquad
I'=[u+j\log q,u+j\log q+1/4).
$$

They are disjoint because
$$
j\log q\geq\log2>1/2.
$$

Associated with each interval and group element $\kappa$ is a cell. One may think of the cells as the individual sheets over that interval, indexed by the finite Galois group.

The shifted cell associated with $\kappa$ is the cell indexed by $g^j\kappa$ over $I'$.

The theorem `exists_val_sections_le` relates simultaneous section conditions on these two families of cells to the filtration-step estimate just established.

### 6.1. The section-space inequality

Choose a weak curve of scale $d$, with zero loss at $q$. In the eventual application $d=R$.

Write $\mathcal U$ for the intersection of the section conditions associated with $y$ on $I$ and $y'$ on $I'$. The source proves the existence of an auxiliary divisor $L$, supported below $u$, with
$$
\deg L-d=-\frac{\tau}{4},
$$
such that
$$
\boxed{
d\,\operatorname{val}\bigl(t_{\mathrm{left}}(S(L))\cap\mathcal U\bigr)
\leq \frac{\tau}{4}e.
}
$$

The symbols $S$ and $t$ belong to the source's weak-curve and tensor structures. The left-hand side measures the normalized size of the simultaneous section space, with the additional divisor condition imposed.

The hypotheses include
$$
\tau\geq0,\qquad \frac{\tau}{4}<d,
$$
positive $\theta$, the nonpositive height and filtration bounds, a positive selected place above $q$, and the small-step assumption from §5.

See [`Cancellation/Sections.lean:103–108`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Cancellation/Sections.lean#L103-L108).

### 6.2. Where Frobenius enters

For an individual sheet $\kappa$, the proof chooses a positive reduction depth
$$
\Delta=(\theta e^u)V_{\mathrm{above}}(q,\{g\}).
$$

It splits a condition of size $\tau+\theta$ according to a real parameter $\sigma$. The two parts live on the original cell and its Frobenius-translated cell.

The source's `fermat` property relates their reductions at $\Delta$. This is implemented in [`red_inf_le`, Sections.lean:78–101](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Cancellation/Sections.lean#L78-L101).

The geometric significance is that two conditions imposed at separated locations can interact after reduction at $q$, because their locations and sheet indices differ by the prescribed Frobenius action.

The parameter $\sigma$ is allowed to vary through every real value. The resulting family of bounds is then converted into a single bound involving the cone sum of the two filtrations.

That conversion has its own substantive proof. The theorem `red_le_sup_coneAdd` advances the parameter in increments of $\theta$. At each stage it intersects the preceding reduction constraint with the next one. Monotonicity of filtration steps and the inequality relating the intersection of two steps to a step of their cone sum control the result.

After sufficiently many increments, the remaining unwanted step vanishes because the filtrations are nonpositive.

See [`Cancellation/CollidingPoints.lean:46–72`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Cancellation/CollidingPoints.lean#L46-L72).

At this point, the small-step bound
$$
\operatorname{val}\leq e
$$
applies directly.

### 6.3. Why zero loss matters

The preceding argument bounds the contribution from each sheet separately.

A bound on each individual reduction does not by itself control the simultaneous intersection. Additional dependence among different sheets could survive reduction.

The zero-loss hypothesis gives precisely the joint-contact condition used by the source to pass from the separate bounds to a bound on their common intersection.

The relevant lattice inequality has the form
$$
\operatorname{lengthMod}_\Delta
 \left(X,\bigcap_\kappa U_\kappa\right)
\leq
\sum_\kappa
\operatorname{lengthMod}_\Delta(X,U_\kappa).
$$

It is proved under a zero joint-contact assumption at a depth at least $\Delta$.

See [`Cancellation/CollidingPoints.lean:17–34`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Cancellation/CollidingPoints.lean#L17-L34).

Summing over sheets recovers the divisor on the base interval $I$, of height $\tau$ and degree $\tau/4$. This yields
$$
d\,\operatorname{lengthMod}_\Delta(\mathcal U,\ldots)
\leq
\operatorname{size}(\Delta)\frac{\tau}{4}e.
$$

Finally, the proof uses the auxiliary divisor
$$
L=\text{the base block on }[u-1/4,u)
   \text{ of height }4d-\tau.
$$

Its degree is
$$
\deg L=\frac{4d-\tau}{4}
=d-\frac{\tau}{4}.
$$

Together with the original base block, the total degree is exactly $d$. The source invokes the vanishing property `base_eq_bot` at that degree and the unramified-base contact estimate for the two blocks. These allow the reduction-length inequality to give the desired dimension bound after cancelling the positive factor $\operatorname{size}(\Delta)$.

See [`Cancellation/Sections.lean:109–158`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Cancellation/Sections.lean#L109-L158).

This identifies the precise mathematical job of the selected unramified prime. It supplies a reduction at which the two Frobenius-related conditions interact, while the zero-loss theorem controls unintended interactions between distinct sheets.

## 7. From section dimensions to an averaged norm

The previous section gives a dimension estimate. The desired conclusion concerns the norm of a centre formed from prime windows.

The bridge is `tendsto_meanAbove_centre₂`.

For a mass-one filtration $Z$, write
$$
M_s(Z)=\operatorname{mean}(Z\vee s)-s,
$$
where $s$ denotes the constant filtration of that value. This is the filtration analogue of the average positive excess above a threshold.

The Riemann–Roch limit used in the proof identifies the limiting excess of the translated centre at threshold $\deg L-d$ with the dimension of the simultaneous section space:
$$
\lim_{A\to\infty}
M_{\deg L-d}(C_{2,\mathrm{translated}})
=
d\,\operatorname{val}
 \bigl(t_{\mathrm{left}}(S(L))\cap\mathcal U\bigr).
$$

The interval lengths are both $1/4$. Each translated filtration has amplitude at most $2R$. The required total degree budget is therefore
$$
2R\cdot\frac14+2R\cdot\frac14=R=d.
$$

The auxiliary divisor was constructed below the two marking intervals, as required by the limit theorem.

See [`FiniteGeneration/RiemannRochWindows.lean:57–81`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/RiemannRochWindows.lean#L57-L81).

Substituting the section-space bound gives
$$
\lim_{A\to\infty}
M_{-\tau/4}(C_{2,\mathrm{translated}})
\leq
\frac{\tau}{4}\frac{\theta}{R}
\leq\frac{\theta}{2}.
$$

In particular, for sufficiently large $A$,
$$
M_{-\tau/4}(C_{2,\mathrm{translated}})\leq\theta.
$$

The source now has all the geometric information it needs. The remaining argument is a calculation with means, bounds and norms.

## 8. Worked estimate — recovering the constant $10$

Let
$$
\eta=C_2(S_A(u),S_A(u+j\log q),A,z,z')
$$
be the original combined centre.

Write
$$
m=\operatorname{wt}\bigl(S_A(u)\cup S_A(u+j\log q)\bigr).
$$

Since the windows are disjoint and each has limiting weight $1/4$,
$$
m\longrightarrow\frac12.
$$

For sufficiently large $A$, we may assume
$$
m\leq1,\qquad
mR\leq\frac R2+\frac{\theta}{4}.
$$

Translation of all the input filtrations downward by $R$ translates their centre downward by $mR$. Hence
$$
C_{2,\mathrm{translated}}=\eta-mR.
$$

The Riemann–Roch estimate gives
$$
\operatorname{mean}
 \left((\eta-mR)\vee(-\tau/4)\right)
\leq\theta-\frac{\tau}{4}.
$$

Set
$$
H=\frac R2+\frac{\theta}{4}.
$$

Because $mR\leq H$, the source obtains the filtration inequality
$$
\eta\vee0
\leq
\left((\eta-mR)\vee(-\tau/4)\right)+H.
$$

Taking means,
$$
\operatorname{mean}(\eta\vee0)
\leq\theta-\frac{\tau}{4}+H.
$$

Now substitute $\tau=2R-3\theta$:
$$
\begin{aligned}
\operatorname{mean}(\eta\vee0)
&\leq
\theta-\frac{2R-3\theta}{4}
+\frac R2+\frac{\theta}{4}\\
&=2\theta.
\end{aligned}
$$

On the other hand, every input filtration has mean at least $-\theta$, so
$$
\operatorname{mean}(\eta)\geq-m\theta\geq-\theta.
$$

The modular identity for filtration means gives
$$
\operatorname{mean}(\eta\vee0)
+\operatorname{mean}(\eta\wedge0)
=\operatorname{mean}(\eta).
$$

Consequently,
$$
\begin{aligned}
\operatorname{mean}(\eta\vee0)
-\operatorname{mean}(\eta\wedge0)
&=2\operatorname{mean}(\eta\vee0)
-\operatorname{mean}(\eta)\\
&\leq4\theta+\theta\\
&=5\theta.
\end{aligned}
$$

Finally, the centre is bounded between $-R$ and $R$. The bounded-filtration norm inequality used in the source gives
$$
\|\eta\|^2
\leq
2R\left(
\operatorname{mean}(\eta\vee0)
-\operatorname{mean}(\eta\wedge0)
\right).
$$

Therefore
$$
\boxed{\|\eta\|^2\leq10R\theta.}
$$

This reconstructs the numerical conclusion of [`Cancellation/Main.lean:75–102`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Cancellation/Main.lean#L75-L102).

The significance of the calculation is the linear dependence on $\theta$. It allows the later truncation argument to make the combined centre arbitrarily small relative to the original norm scale.

## 9. Removing the boundedness hypothesis

We return to two marks with
$$
\|x\|,\|x'\|\leq T.
$$

The source proves a uniform tail theorem. For every fixed natural number $k$, for all sufficiently large $R$, every admissible mark satisfies
$$
\operatorname{dist}
\left(
\operatorname{truncate}_{RT}(x),x
\right)
\leq\frac T{R^k}.
$$

The threshold in $R$ is uniform over the relevant grounds, finite sets, marks and positive norm scales.

The proof normalizes the mark by $T$, invokes a tail estimate for the resulting norm-one point, and uses exponential decay to dominate any prescribed inverse power of $R$.

See [`FiniteGeneration/RiemannRochWindows.lean:113–133`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/RiemannRochWindows.lean#L113-L133).

### Choosing all constants before the model

Given $\varepsilon>0$, choose $R\geq3$ sufficiently large that

$$
\frac{10}{R}\leq\left(\frac{\varepsilon}{2}\right)^2,
\qquad
\frac1R\leq\frac{\varepsilon}{2},
$$
and the uniform truncation theorem holds with exponent $6$.

The source then takes
$$
\boxed{\delta=\frac1{R^6}.}
$$

This choice precedes the field, prime, action, marks and norm scale.

Assume
$$
\|(g^j)_*x\mathbin{\dot+}x'\|
\leq\frac T{R^6}.
$$

Truncate every Galois translate of both marks at height $RT$.

Each truncated filtration is bounded between $-RT$ and $RT$. It retains the required nonpositive-height property. The original marks have mean zero, and truncation changes the filtration by at most $T/R^6$, so the resulting means are at least
$$
-\frac{T}{R^2}.
$$

The transported opposition error increases by at most the sum of the two truncation errors. Thus
$$
\|\widetilde z_{kg^j}\mathbin{\dot+}\widetilde z'_k\|
\leq\frac{3T}{R^6}.
$$

Apply the bounded-filtration theorem with its parameters set to
$$
R_{\mathrm{bd}}=RT,\qquad
\theta=\frac T{R^2},\qquad
\zeta=\frac{3T}{R^6}.
$$

Its crucial compatibility condition holds because
$$
R_{\mathrm{bd}}\zeta
=
\frac{3T^2}{R^5}
\leq\frac{T^2}{R^4}
=\theta^2,
$$
using $R\geq3$.

The resulting combined centre satisfies
$$
\begin{aligned}
\|\widetilde C_2\|^2
&\leq10R_{\mathrm{bd}}\theta\\
&=10(RT)\frac T{R^2}\\
&=\frac{10}{R}T^2\\
&\leq\frac{\varepsilon^2}{4}T^2.
\end{aligned}
$$

Hence
$$
\|\widetilde C_2\|\leq\frac{\varepsilon T}{2}.
$$

Stability of the centre under perturbation, together with the eventual weight bound $m\leq1$, gives
$$
\operatorname{dist}(C_2,\widetilde C_2)
\leq \frac{T}{R^6}
\leq\frac{\varepsilon T}{2}.
$$

The triangle inequality now yields
$$
\boxed{\|C_2\|\leq\varepsilon T.}
$$

The original source performs these choices and estimates in [`Cancellation/Main.lean:114–175`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Cancellation/Main.lean#L114-L175).

## 10. Returning to the original prime windows

Fix the parameter $b>0$ in the definition of `Cancels`. Set
$$
A=bX,\qquad u=\log b-\frac14.
$$

Then
$$
\frac A{e^{u+1/4}}=X,
$$
and
$$
\frac A{e^{u+j\log q+1/4}}=\frac X{q^j}.
$$

The two intervals used in the geometric calculation therefore recover exactly the two prime windows in the theorem.

The source identifies the filtration associated with the first model point $\eta_X$ with the first centre, and identifies the second-window `markTerms` with the corresponding filtration pairing.

See [`RiemannRochWindows.lean:91–109`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/RiemannRochWindows.lean#L91-L109).

Combining the reduction in §3 with the bound just established,
$$
\begin{aligned}
\|\eta_X\|^2+
\operatorname{markTerms}(x',S',bX,\eta_X)
&\leq\langle\eta_X,C_2\rangle\\
&\leq\|\eta_X\|\|C_2\|\\
&\leq T\cdot\varepsilon T\\
&=\varepsilon T^2.
\end{aligned}
$$

This is the required cancellation theorem.

## 11. How cancellation enters the trace-size proof

At level $n$, the sample marks in the previous chapter have norms bounded by
$$
T=B\sqrt n,
$$
where $B$ is independent of $n$.

To obtain cancellation with error $\varepsilon n$, apply the present theorem with tolerance
$$
\varepsilon_{\mathrm{local}}=\frac{\varepsilon}{B^2}.
$$

The theorem returns a positive opposition tolerance $\delta_{\mathrm{local}}$, independent of the level.

Whenever
$$
\|(g^j)_*x\mathbin{\dot+}x'\|^2
\leq\delta_{\mathrm{local}}^2B^2n,
$$
we have
$$
\|(g^j)_*x\mathbin{\dot+}x'\|
\leq\delta_{\mathrm{local}}T.
$$

The cancellation error is therefore
$$
\varepsilon_{\mathrm{local}}T^2
=
\frac{\varepsilon}{B^2}B^2 n
=\varepsilon n.
$$

The division-field setting supplies `HasDisjointSheetsOver` at every good prime by providing a curve at each positive scale and zero loss at unramified primes.

This substitution is visible in [`FiniteGeneration/Main.lean:59–99`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Main.lean#L59-L99).

The result is precisely the cancellation clause required by `Rep.Curved`. In the later digit argument, an excessively large spread would furnish the nearly opposite marks to which this clause applies.

[Continuation: counting sections by the slopes of a limiting filtration](GLN-RIEMANN-ROCH-LIMIT.md).

## 12. Boundary of the reconstruction

The main numerical argument can now be followed from the opposition hypothesis through the section-space bound, the Riemann–Roch limit, the constant $10$, and the final choice $\delta=R^{-6}$.

Three deeper inputs remain particularly important.

| Geometric input | Exact role | Exposition status |
|---|---|---|
| Weak curves with zero loss at unramified places | Supplies the Frobenius reduction property and independence of different sheets | Used through the division-field interface |
| Dimension and filtration limit theorem | Converts simultaneous section dimensions into an asymptotic mean-excess identity | Located at the underlying Riemann–Roch proof |
| Uniform tail estimates for marks | Allows truncation with constants independent of level and finite sample space | Normalization and application reconstructed |

The underlying Riemann–Roch theorem merits particular attention. In [`Sections/RiemannRoch/Limit.lean:44–63`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Limit.lean#L44-L63), the proof passes to arbitrary sequences and ultrafilters, invokes `Dimension.val_eq`, and uses convergence of filtrations together with a Harder–Narasimhan identity.

Those steps are substantial. The present chapter identifies their exact use without deriving the geometric foundations they depend on.

A suitable next chapter in this arithmetic lane would reconstruct **the section-dimension identity `Dimension.val_eq` and its passage to the prime-window Riemann–Roch limit**. That would address the main remaining transition in the argument above while leaving the separate cover-companion exposition untouched.

---

*Review status: upstream source inspected at the pinned revision. No independent replay was performed for this exposition.*
