# From a Frobenius congruence to containment of limiting sections

*Draft continuation of the [fixed-divisor vanishing chapter](GLN-FIXED-DIVISOR-VANISHING.md). Source revision [constantterm/gln@9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451/). This chapter follows the reduction congruence to its underlying geometric hypothesis and reconstructs how individual Frobenius places are combined.*

## 1. The geometric statement behind vanishing

The previous chapter showed that the reduction loss of a fixed section space against a thin moving divisor is negligible compared with the degree of that moving divisor.

Its argument used an exact containment wherever the fixed divisor had enough spare vanishing.

The theorem supplying this containment is [`red_eq_red_const_le_far`, FermatCongruence.lean:77–81](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/FermatCongruence.lean#L77-L81).

Write $D$ for the fixed divisor, $F$ for the moving divisor and $f$ for the requested depth profile. The source assumes
$$
F(u)+\frac{f(y)}{\operatorname{freq}(u)}
\leq D(yu)
\qquad
\text{whenever }f(y)>0,\ F(u)>0.
$$

The conclusion is
$$
\boxed{
\operatorname{red}_{\Delta_f}\bigl(\overline{S(D)}\bigr)
\subseteq
\operatorname{red}_{\Delta_f}(Z_F).
}
$$

Here $\Delta_f$ is the limiting depth attached to $f$, $\overline{S(D)}$ is the copy of the fixed section space in the limiting bundle, and $Z_F$ is the limiting space of translated sections.

The frequency denominator is essential. It appears when the depth contribution of a Frobenius place is expressed in the coordinates of the moving divisor.

## 2. The literal hypotheses

The theorem works with a sheet group $K$, a system of places $V$ and its Frobenius law, a weak curve $S$ of scale $d$, and a system of scales $X$ tending to infinity along which that law holds.

The source requires:

- $D$ and $F$ are nonnegative integrable divisors.
- $F$ is admissible at scale $d$.
- $f$ is integrable and lower semicontinuous.
- The displayed domination inequality holds pointwise whenever both indicated values are positive.

The definition of admissibility deserves attention. It requires an integrable function $c$ of the logarithmic coordinate alone such that
$$
F(u,\kappa)\leq c(u)
\quad\text{for every sheet }\kappa,
\qquad
\operatorname{Weil.deg}(c)<d.
$$

Thus a common majorant must work across the sheets. The inequality $\deg F<d$ by itself does not express the full hypothesis.

See [`Cover/Point.lean:167–187`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/Point.lean#L167-L187).

The theorem imposes no corresponding admissibility requirement on the fixed divisor $D$. In its application to fixed-divisor vanishing, $f$ is nonnegative. The literal theorem states its comparison only on the positive locus of $f$.

## 3. What the weak curve supplies

The relevant property of a weak curve is inherited from the structure `IsPrecurve`.

For a good prime $p$, a nonzero integer $j$, a positive depth $\delta$, and a measurable set $A$ of sheets, let
$$
\phi_g=\operatorname{frob}(p,g)^j.
$$

The source defines domination of $D'$ by $D$ at this depth through the inequality
$$
D'(z)+
\frac{\delta}{
\min\{\operatorname{freq}(z),
      \operatorname{freq}(\phi_gz)\}}
\leq D(\phi_gz)
$$
whenever $D'(z)>0$.

If this holds for every $g\in A$, the `fermat` field of `IsPrecurve` gives
$$
\boxed{
\operatorname{red}_{\delta V_{\rm above}(p,A)}
 S(L+D)
\subseteq
\operatorname{red}_{\delta V_{\rm above}(p,A)}
 S(L+D').
}
$$

The auxiliary divisor $L$ is common to both section spaces, and $L+D'$ must be admissible.

This is the precise geometric input in [`Cover/Defs.lean:14–26`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/Defs.lean#L14-L26).

A weak curve additionally has approximation properties for translated divisors and thin translated bumps. These are recorded in [`WeakCurve/Defs.lean:19–24`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/WeakCurve/Defs.lean#L19-L24).

**The important proof boundary occurs here.** The single-place congruence is a supplied property of the precurve. The argument reconstructed below proves how that property yields the required global limiting containment. Establishing that the constructed arithmetic curves possess this property is a separate geometric obligation.

## 4. A single place — deriving the frequency correction

The substantive coordinate calculation appears in [`PointDepth.lean:112–123`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/PointDepth.lean#L112-L123).

Fix a point $x$ at which we evaluate the moving family. Write
$$
F_x(z)=F(x^{-1}z)
$$
for the translated divisor.

Choose a good prime $p$, a sheet $g$, and put
$$
\phi=\operatorname{frob}(p,g).
$$

The source uses the exponent
$$
j=-1.
$$

Define
$$
y=\phi^{-1}x.
$$

The contribution of this place to the depth of the profile $f$ is
$$
w_{p,g}(x)=\operatorname{freq}(y)f(y).
$$

Suppose this contribution is positive. We want to apply the precurve congruence to $D$ and $F_x$.

Take any $z$ with $F_x(z)>0$, and set
$$
u=x^{-1}z.
$$

Then
$$
F_x(z)=F(u),
\qquad
yu=\phi^{-1}xx^{-1}z=\phi^{-1}z.
$$

The original domination hypothesis gives
$$
F_x(z)+\frac{f(y)}{\operatorname{freq}(u)}
\leq D(\phi^{-1}z).
$$

It remains to identify the second term with the one demanded by `IsPrecurve.fermat`.

Frequency is multiplicative, and a Frobenius point has frequency $p$. Hence
$$
\operatorname{freq}(\phi^{-1}z)
=\frac{\operatorname{freq}(z)}p
\leq\operatorname{freq}(z).
$$

Consequently,
$$
\begin{aligned}
\frac{w_{p,g}(x)}
{\min\{\operatorname{freq}(z),
       \operatorname{freq}(\phi^{-1}z)\}}
&=
\frac{\operatorname{freq}(y)f(y)}
     {\operatorname{freq}(\phi^{-1}z)}\\
&=
\frac{\operatorname{freq}(y)f(y)}
     {\operatorname{freq}(yu)}\\
&=\frac{f(y)}{\operatorname{freq}(u)}.
\end{aligned}
$$

The two inequalities coincide exactly.

Thus the pointwise hypothesis of the limiting theorem supplies the precurve's required domination at every contributing Frobenius place.

### Numerical check

Suppose
$$
p=5,\qquad
\operatorname{freq}(x)=100,\qquad
\operatorname{freq}(u)=2.
$$

Then
$$
\operatorname{freq}(y)=20,\qquad
\operatorname{freq}(z)=200,\qquad
\operatorname{freq}(\phi^{-1}z)=40.
$$

If $f(y)=0.3$, the local depth is
$$
w_{p,g}(x)=20(0.3)=6.
$$

The precurve's normalized correction is
$$
\frac6{\min(200,40)}=0.15.
$$

The original pointwise hypothesis uses
$$
\frac{0.3}{2}=0.15.
$$

This checks both the factor and the direction of Frobenius transport. The inverse exponent is what produces the required denominator.

## 5. From individual sheets to the full prime depth

The precurve congruence is formulated for a constant depth over a measurable set of sheets.

The weights
$$
g\longmapsto w_{p,g}(x)
$$
vary with the sheet. A further argument is therefore required.

For fixed section spaces $A,B$, consider the set of depths
$$
\mathcal I(A,B)=
\{\delta:\operatorname{red}_\delta(A)
               \subseteq\operatorname{red}_\delta(B)\}.
$$

The source uses the fact that these depths form a closed ideal. In particular, a valid containment persists upon decreasing the depth, and compatible depth conditions can be assembled through the lattice operations and closure.

Fix $a>0$ and a measurable set $A_0$ such that
$$
a<w_{p,g}(x)\qquad(g\in A_0).
$$

The preceding calculation proves domination at depth $w_{p,g}(x)$ individually. Monotonicity gives domination at the common smaller depth $a$.

The precurve congruence now applies simultaneously to $A_0$, giving containment at
$$
aV_{\rm above}(p,A_0).
$$

Because this argument works for every such measurable lower bound, the chart's closed-ideal theorem gives containment at the depth of the entire varying weight function:
$$
V.\operatorname{chart}_p(w_{p,\cdot}(x)).
$$

For a prime outside the good set, its chart contribution is zero in this construction.

The source proves this transition in [`WeakCurve/Fermat.lean:62–65,88–94`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/WeakCurve/Fermat.lean#L62-L94).

### A finite-sheet illustration

Suppose a prime has two disjoint sheet contributions $V_1,V_2$, with weights $2$ and $5$.

The required total depth is
$$
2V_1+5V_2.
$$

The constant-depth congruences give containment separately at the depths of the two sheet components. Disjointness allows the reduction constraints to be combined.

The general chart theorem implements the corresponding passage for measurable weights without assuming a finite collection of distinct weight values.

## 6. Combining different primes

For a continuous compactly supported bump $f$, define
$$
\delta_x=
\sum_p
V.\operatorname{chart}_p
\left(
g\mapsto
\operatorname{freq}(\phi_{p,g}^{-1}x)
f(\phi_{p,g}^{-1}x)
\right).
$$

This is `V.depthAt f x`.

At a fixed $x$, compact support makes the sum finite. Indeed, if $f$ vanishes outside the logarithmic interval $[-R,R]$, then a contributing prime must satisfy
$$
-R\leq x.u-\log p\leq R.
$$

Equivalently,
$$
e^{x.u-R}\leq p\leq e^{x.u+R}.
$$

Only finitely many primes can occur.

See [`PointDepth.lean:15–40`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/PointDepth.lean#L15-L40).

The prime depths are pairwise disjoint in the depth lattice. The source therefore assembles the separate prime congruences into one:
$$
\boxed{
\operatorname{red}_{\delta_x}S(L+D)
\subseteq
\operatorname{red}_{\delta_x}S(L+F_x).
}
$$

This uses [`red_le_sum_chart` and `red_le_finsum_chart`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/WeakCurve/Fermat.lean#L76-L107).

The result holds at each fixed point $x$, subject to the admissibility condition $L+F_x$.

## 7. Passing to the limiting geometry

The source proves a slightly stronger theorem than the one used in the fixed-divisor chapter.

Take another divisor $L$, with $L+F$ admissible. Then
$$
\boxed{
\operatorname{red}_{\Delta_f}
\left(\overline{S(D)}\wedge Z_L\right)
\subseteq
\operatorname{red}_{\Delta_f}(Z_{L+F}).
}
$$

See [`FermatCongruence.lean:66–75`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/FermatCongruence.lean#L66-L75).

Let $x_n$ be the central points belonging to the chosen scale system. At each such point, use the finite-depth result with the common auxiliary divisor $L_{x_n}$. This gives
$$
\operatorname{red}_{\delta_{x_n}}S(D+L_{x_n})
\subseteq
\operatorname{red}_{\delta_{x_n}}S((L+F)_{x_n}).
$$

Left translation preserves admissibility, so the required hypothesis is available at every $n$.

Three convergence statements now enter.

### The moving target

The section space
$$
S((L+F)_{x_n})
$$
has limiting subspace $Z_{L+F}$.

This uses the weak-curve approximation property and the limiting bundle's subspace convergence theorem.

### The fixed and moving source conditions

The source proves
$$
S(D+L_{x_n})
\longrightarrow
\overline{S(D)}\wedge Z_L.
$$

There is an instructive elementary argument inside this step.

For fixed integrable nonnegative divisors $D,L$,
$$
\deg(D\wedge L_{x_n})\longrightarrow0
$$
as the central translation tends to infinity.

To see why, approximate both by compactly supported divisors with arbitrarily small $L^1$ errors. Eventually the two approximating supports are disjoint. The original overlap is then bounded by the sum of the two approximation errors.

Moreover,
$$
D+L_{x_n}
=(D\vee L_{x_n})+(D\wedge L_{x_n}).
$$

The weak-curve dimension continuity estimate makes the difference between the section spaces for $D+L_{x_n}$ and $D\vee L_{x_n}$ tend to zero.

The precurve property
$$
S(D\vee L_{x_n})=S(D)\wedge S(L_{x_n})
$$
identifies the latter space with the desired intersection.

This is the proof of [`subLim_add_far`, Sections.lean:15–53](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Sections.lean#L15-L53).

### The depth

For a continuous compactly supported $f$, the finite depth $\delta_{x_n}$ converges in the limiting depth system to $\Delta_f$.

The Frobenius-law hypothesis supplies the required distributional convergence for continuous compactly supported test functions. The limiting chart then identifies the resulting depth.

See [`FarFibre/Chart.lean:28–48`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Chart.lean#L28-L48).

The limiting-bundle reduction theorem `red_le_red` passes the containment through these three simultaneous limits.

## 8. Why lower semicontinuity is sufficient

The original theorem allows $f$ to be lower semicontinuous and integrable. Continuity and compact support were used only for the intermediate bump-profile argument.

The source extends the result using the closed ideal of permissible reduction depths.

Suppose a point $x$ and a real number $a$ satisfy
$$
0<a<f(x).
$$

Lower semicontinuity gives a neighbourhood of $x$ on which
$$
f(y)>a.
$$

Choose a continuous compactly supported function $g$ taking values in $[0,a]$, equal to $a$ on a smaller neighbourhood of $x$, and vanishing outside the first neighbourhood.

Then
$$
g(y)>0\quad\Longrightarrow\quad g(y)\leq f(y).
$$

The original pointwise hypothesis immediately implies
$$
F(u)+\frac{g(y)}{\operatorname{freq}(u)}
\leq D(yu)
$$
on the required positive loci.

The already-proved bump case therefore gives reduction containment at $\Delta_g$.

These local bump bounds are available for every point and every positive threshold below $f(x)$. The chart's local closed-ideal theorem consequently gives containment at the full depth $\Delta_f$.

The construction appears explicitly in [`farDepth_mem`, Chart.lean:106–118](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Chart.lean#L106-L118).

Finally, take $L=0$. Since $Z_0=\top$, the stronger theorem reduces to
$$
\operatorname{red}_{\Delta_f}\bigl(\overline{S(D)}\bigr)
\subseteq
\operatorname{red}_{\Delta_f}(Z_F).
$$

This is the original `red_eq_red_const_le_far` statement.

## 9. Its precise use in fixed-divisor vanishing

In the previous chapter, the moving divisor was initially a thin bump $\psi$. For each local neighbourhood, the proof selected a measurable good region $G$ and used
$$
F=\mathbf1_G\psi.
$$

This restricted divisor need not be continuous. The reduction theorem permits it because $F$ is an integrable nonnegative divisor and satisfies
$$
0\leq F\leq\psi.
$$

Admissibility follows by monotonicity from that of $\psi$.

The local depth profile is a nonnegative constant multiplied by the indicator of an open ball. It is lower semicontinuous and integrable.

These are precisely the hypotheses needed by the theorem reconstructed above. The reduction loss on this good region is zero. Only the omitted portion of the moving divisor needs to be estimated.

See [`Vanishing.lean:37–55`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Vanishing.lean#L37-L55).

## 10. Where this branch should stop

The reconstruction now reaches a meaningful geometric boundary.

| Step | Mathematical status in this reconstruction |
|---|---|
| Conversion of the original inequality to inverse-Frobenius domination | Derived explicitly |
| Passage from variable sheet weights to prime depths | Reconstructed using the chart's closed-ideal property |
| Combination of prime depths | Reconstructed using disjointness and compact support |
| Separation of fixed and moving divisor conditions | Derived through the vanishing overlap estimate |
| Extension to lower semicontinuous profiles | Reconstructed through local bump approximation |
| Single-place Frobenius reduction congruence | Supplied by `IsPrecurve.fermat` |
| Construction of limiting bundles and compatibility of reduction with their limits | Used through the source's geometric foundations |

**Recommendation: park this branch of the arithmetic exposition here.**

The direction from `IsPrecurve.fermat` through fixed-divisor vanishing, residual rank zero, the section-dimension identity and cancellation is now sufficiently explicit to identify the remaining geometric obligation. Continuing further would require a dedicated account of how the arithmetic geometric models realize the precurve congruence and the associated limiting structures.

The most useful next arithmetic chapter would return to the complementary Bézout estimate behind `HasCurves`, where the small-cost approximation of marks enters. That develops a distinct missing part of the trace-generation proof without duplicating this congruence branch.

---

*Review status: reconstructed from upstream revision `9924a353b78b2920c20fdf585ae0e302d6206451`. The numerical calculation checks the frequency normalization. The existence of arithmetic models satisfying the precurve hypotheses has not been independently established here. The upstream formal checks are separate from this reconstruction.*
