# Why a fixed divisor becomes negligible against thin moving sections

*Draft continuation of the [thin-divisor chapter](GLN-THIN-DIVISOR.md). Upstream source [constantterm/gln@9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451/). This chapter reconstructs the fixed-divisor vanishing estimate used in the rank comparison. The underlying weak-curve congruence and limiting geometry remain explicit inputs.*

## 1. The estimate needed by the rank argument

The previous chapter constructed a least coefficient lattice capable of absorbing the reductions of a section space against thin moving divisors.

Its construction depended on a particular estimate. Fix a divisor $D$, and consider its section space $S(D)$ inside the original geometric bundle. Let $\psi$ be a thin divisor whose sections are viewed in the limiting bundle.

We need the following quantity to become negligible:
$$
\operatorname{lengthMod}_{\Delta_D}
\left(\overline{S(D)},Z_\psi\right),
$$
where
$$
\Delta_D=X.\operatorname{farDepth}(D),
\qquad
Z_\psi=X.\operatorname{farSections}(S,\psi).
$$

The bar denotes the copy of the original section space in the limiting bundle.

The essential result is
$$
\boxed{
\operatorname{lengthMod}_{\Delta_D}
\left(\overline{S(D)},Z_\psi\right)
=o\left(\frac{\deg\psi}{d}\right).
}
$$

Here $d>0$ is the scale of the weak curve.

This is [`IsWeakCurve.eventually_lengthMod_le`, Vanishing.lean:148–150](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Vanishing.lean#L148-L150).

The proof obtains this small factor by moving slightly inward from the depth prescribed by $D$. That creates enough room to apply a geometric reduction congruence. The cost of restoring the original depth is then controlled by the small codimension of the moving section space.

## 2. Hypotheses, normalization and the two scales

The theorem assumes the following data.

- A sheet group $K$ and a system of places $V$ with Frobenius law.
- A weak curve $S$ of positive scale $d$.
- A system of scales $X$ tending to infinity along which the Frobenius law holds.
- A fixed nonnegative integrable divisor $D$ on the space of logarithmic coordinates and sheets.

The divisor $D$ need not be continuous or compactly supported.

There are two separate limiting operations.

First, the system $X$ constructs a limiting geometry. For instance, the moving section space $Z_\psi$ is obtained by taking the limit of the spaces attached to translates of $\psi$ along $X$.

Second, within that limiting geometry, the test divisor $\psi$ becomes thin.

See [`FarFibre/Defs.lean:76–83`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Defs.lean#L76-L83).

The exact quantifiers are
$$
\forall D\text{ as above},\quad
\forall\varepsilon>0,\quad
\forall^{\mathrm{eventual}}\psi\text{ in the thin filter},
$$
$$
\operatorname{lengthMod}_{\Delta_D}
\left(\overline{S(D)},Z_\psi\right)
\leq
\varepsilon\frac{\deg\psi}{d}.
$$

Expanding the thin filter, there exists a radius $r>0$ such that for every nonnegative, continuous, compactly supported bump $\chi$ of positive degree, supported within distance $r$ of the identity, the estimate holds for
$$
\psi=s\chi
$$
when $s>0$ is sufficiently small.

The threshold on $s$ can depend on $\chi$. Both the radius and the threshold may depend on the fixed divisor and the requested error.

See [`Cover/Divisor/Defs.lean:11–25`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/Divisor/Defs.lean#L11-L25).

### A stronger uniformity in the actual proof

The source proves a stronger statement first. Write
$$
D_x(y)=D(x^{-1}y).
$$

For every fixed $D$ and $\varepsilon>0$, eventually along the thin filter,
$$
\boxed{
\forall x,\quad
\operatorname{lengthMod}_{\Delta_{D_x}}
\left(\overline{S(D_x)},Z_\psi\right)
\leq\varepsilon\frac{\deg\psi}{d}.
}
$$

The choice of sufficiently thin $\psi$ works simultaneously for every left translate $D_x$.

The fixed-divisor theorem is obtained by taking $x=1$.

See [`Vanishing.lean:102–150`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Vanishing.lean#L102-L150).

## 3. What vanishing means

For subspaces $A,B$ and a nonnegative depth $\delta$, the quantity
$$
\operatorname{lengthMod}_{\delta}(A,B)
$$
measures their relative dimension loss after reduction at depth $\delta$.

It is nonnegative, and
$$
\operatorname{lengthMod}_{\delta}(A,B)=0
\quad\Longleftrightarrow\quad
\operatorname{red}_{\delta}(A)
\subseteq
\operatorname{red}_{\delta}(B).
$$

A basic upper bound is
$$
\operatorname{lengthMod}_{\delta}(A,B)
\leq
\operatorname{size}(\delta)\operatorname{relVal}(A,B).
$$

The source also proves the important stability inequality
$$
\boxed{
\left|
\operatorname{lengthMod}_{\delta}(A,B)
-
\operatorname{lengthMod}_{\delta'}(A,B)
\right|
\leq
\|\delta-\delta'\|\operatorname{relVal}(A,B).
}
$$

See [`Ground/Lattice/Contact.lean:93–105,246–258`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Ground/Lattice/Contact.lean#L93-L258).

For a moving section space, the weak-curve dimension estimate supplies
$$
\operatorname{relVal}(A,Z_\psi)
\leq\frac{\deg\psi}{d}
$$
for every $A$.

See [`FarFibre/Sections.lean:66–84`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Sections.lean#L66-L84).

Combining these facts gives
$$
\left|
\operatorname{lengthMod}_{\delta}(A,Z_\psi)
-
\operatorname{lengthMod}_{\delta'}(A,Z_\psi)
\right|
\leq
\|\delta-\delta'\|\frac{\deg\psi}{d}.
$$

This explains why altering the depth by a small amount is affordable.

The elementary upper bound alone would give
$$
\operatorname{lengthMod}_{\Delta_D}
\left(\overline{S(D)},Z_\psi\right)
\leq
\deg D\frac{\deg\psi}{d}.
$$

The coefficient $\deg D$ is fixed. The goal is to replace it by an arbitrarily small $\varepsilon$.

## 4. The geometric mechanism — when reduction gives exact containment

The source's basic congruence statement compares a fixed section space with a moving one.

Suppose $D$ is the fixed divisor, $P$ is an admissible moving divisor, and $f$ is a nonnegative integrable, lower semicontinuous depth profile.

Assume that whenever $f(y)>0$ and $P(u)>0$,
$$
P(u)+\frac{f(y)}{\operatorname{freq}(u)}
\leq D(yu).
$$

Then
$$
\operatorname{red}_{\Delta_f}\left(\overline{S(D)}\right)
\subseteq
\operatorname{red}_{\Delta_f}(Z_P).
$$

In particular,
$$
\operatorname{lengthMod}_{\Delta_f}
\left(\overline{S(D)},Z_P\right)=0.
$$

See [`FermatCongruence.lean:66–81`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/FermatCongruence.lean#L66-L81).

The inequality expresses a degree of spare vanishing. The strength of the fixed section condition at $yu$ must cover both the moving divisor condition at $u$ and the requested reduction depth at $y$, adjusted by the frequency.

For a very thin moving divisor, $u$ is close to the identity, so its frequency is close to one and $yu$ is close to $y$.

The obvious obstruction is that taking $f=D$ leaves little room for the additional positive term $P(u)$. Also, the original divisor may be irregular, so $D(yu)$ need not resemble $D(y)$ pointwise.

The rest of the proof addresses these two difficulties through approximation and truncation.

## 5. First quantitative step — controlling the exceptional region

The source first proves a conditional estimate for continuous compactly supported profiles.

Let $D,f,e,\psi$ be nonnegative bumps. Suppose $\psi$ is admissible, and choose $b,\theta>0$ such that
$$
\operatorname{freq}(u)^{-1}\leq b
$$
on the positive support of $\psi$.

Assume that whenever $f(y)>0$, $\psi(u)>0$, and
$$
D(yu)<\psi(u)+bf(y)+\theta,
$$
we have
$$
f(y)\leq e(yu).
$$

Thus $e$ bounds the requested depth at every point where the domination inequality might fail.

Then
$$
\boxed{
\operatorname{lengthMod}_{\Delta_f}
\left(\overline{S(D)},Z_\psi\right)
\leq
\deg e\frac{\deg\psi}{d}.
}
$$

This is [`lengthMod_le_of_charge`, Vanishing.lean:18–73](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Vanishing.lean#L18-L73).

### How the local argument works

Fix a point $x$. Uniform continuity of $D$ and $f$ allows the proof to choose a neighbourhood of $x$ on which both functions vary by controlled amounts.

The neighbourhood is chosen small enough that the set
$$
G_x=
\left\{
u:
\psi(u)+b(f(x)+\kappa)+\frac{\theta}{4}
\leq D(xu)
\right\}
$$
satisfies the geometric domination condition throughout that neighbourhood.

Restrict the moving divisor to $G_x$:
$$
P_x=\mathbf1_{G_x}\psi.
$$

The reduction congruence gives exact containment for $P_x$ on the local region.

To restore the full divisor $\psi$, one pays for its omitted portion. The weak-curve continuity estimate gives
$$
\operatorname{dist}(Z_{P_x},Z_\psi)
\leq
\frac1d\int|\psi-P_x|.
$$

On the exceptional region, the assumption on $e$ bounds the lost contribution by $e(yu)\psi(u)$.

The source obtains a local integral bound with density
$$
g(y)=\frac1d\int e(yu)\psi(u)\,du.
$$

A separate result for Lipschitz functionals additive on disjoint depths passes from these neighbourhood estimates to the global integral. See [`Ground/Lattice/Density.lean:184–195`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Ground/Lattice/Density.lean#L184-L195).

### Where the factor $\deg\psi$ comes from

The concluding calculation is elementary. Fubini's theorem and invariance of the measure under translation give
$$
\begin{aligned}
\int g(y)\,dy
&=\frac1d\int\!\!\int e(yu)\psi(u)\,du\,dy\\
&=\frac1d\int\psi(u)
\left(\int e(yu)\,dy\right)du\\
&=\frac1d\int\psi(u)\deg e\,du\\
&=\deg e\frac{\deg\psi}{d}.
\end{aligned}
$$

This is the first source of the correct normalization. An exceptional region of small integrated cost contributes that cost multiplied by the moving divisor's degree.

## 6. Second quantitative step — using a nearby continuous divisor

Now let $D$ be an arbitrary nonnegative integrable divisor.

Choose a nonnegative continuous compactly supported approximation $F$, and suppose the proposed depth profile $f$ satisfies the stronger margin inequality
$$
\psi(u)+bf(y)+\theta
\leq
(1-\eta)F(yu)
$$
whenever $f(y)>0$ and $\psi(u)>0$, where
$$
\eta>0,\qquad b\geq1.
$$

The source proves
$$
\boxed{
\operatorname{lengthMod}_{\Delta_f}
\left(\overline{S(D)},Z_\psi\right)
\leq
\frac{\|D-F\|_1}{\eta}\frac{\deg\psi}{d}.
}
$$

See [`lengthMod_le_of_near`, Vanishing.lean:75–100](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Vanishing.lean#L75-L100).

### Worked inequality

First suppose $D$ is itself continuous.

At a point where the required congruence margin fails,
$$
D(yu)<\psi(u)+bf(y)+\theta.
$$

By the stronger margin condition,
$$
D(yu)<(1-\eta)F(yu).
$$

Therefore
$$
F(yu)-D(yu)>\eta F(yu).
$$

Moreover, the margin condition and $b\geq1$ imply
$$
f(y)\leq F(yu).
$$

Combining these,
$$
f(y)\leq
\frac{|F(yu)-D(yu)|}{\eta}.
$$

We can therefore use the exceptional-region estimate with
$$
e=\frac{|F-D|}{\eta}.
$$

Its degree is exactly $\|F-D\|_1/\eta$, which proves the desired inequality.

For general integrable $D$, the source first approximates it by another continuous test divisor $D'$, applies this argument to $D'$, and controls the change from $S(D')$ to $S(D)$ through the weak-curve continuity and reduction-length continuity estimates. The error from this second approximation is then sent to zero.

This auxiliary approximation is distinct from the fixed choice of $F$ used to create the margin.

## 7. Constructing the truncated depth profile

The remaining question is how to choose $f$ so that it is close to $D$ in integrated size while leaving enough room for the margin inequality.

Fix $\varepsilon>0$.

The source first chooses
$$
0<\eta<1,\qquad
(\deg D+\varepsilon)\eta\leq\frac{\varepsilon}{8}.
$$

Then choose a continuous test divisor $F$ satisfying
$$
\|D-F\|_1\leq\eta\frac{\varepsilon}{4}.
$$

Next choose $\kappa>0$ such that lowering $F$ by $\kappa$ removes little degree:
$$
\deg F-\deg(F-\kappa)_+
\leq\frac{\varepsilon}{4}.
$$

The existence of such a $\kappa$ follows from dominated convergence, since
$$
(F-\kappa)_+\longrightarrow F,
\qquad
0\leq(F-\kappa)_+\leq F.
$$

See [`FermatCongruence.lean:12–26`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/FermatCongruence.lean#L12-L26).

The source now makes the specific choice
$$
\boxed{
f=(1-\eta)^2(F-\kappa)_+.
}
$$

This performs two operations.

- Lowering by $\kappa$ creates an additive margin for variation under small translations.
- Multiplication by $(1-\eta)^2$ creates a multiplicative margin for the frequency correction and the approximation error.

### Checking the degree loss

Write $G=(F-\kappa)_+$. Since $0\leq G\leq F$,
$$
\begin{aligned}
\deg F-\deg f
&=\deg F-(1-\eta)^2\deg G\\
&=(\deg F-\deg G)
 +(2\eta-\eta^2)\deg G\\
&\leq\frac{\varepsilon}{4}
 +2\eta\deg F\\
&\leq\frac{\varepsilon}{4}
 +2\eta(\deg D+\varepsilon)\\
&\leq\frac{\varepsilon}{2}.
\end{aligned}
$$

Consequently,
$$
\|D-f\|_1
\leq\|D-F\|_1+\|F-f\|_1
\leq\frac{3\varepsilon}{4}.
$$

This is the exact error budget developed in [`Vanishing.lean:104–120,135–141`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Vanishing.lean#L104-L141).

## 8. Why the margin works simultaneously for all translates

Set
$$
b=\frac1{1-\eta},
\qquad
\theta=(1-\eta)\frac{\kappa}{3}.
$$

For a sufficiently thin $\psi$, the source ensures all the following properties:

$$
\psi(u)\leq\theta,
$$
$$
\operatorname{freq}(u)^{-1}\leq b
\quad\text{whenever }\psi(u)>0,
$$
and
$$
|F(zu)-F(z)|<\frac{\kappa}{3}
\quad\text{for every }z
\text{ whenever }\psi(u)>0.
$$

The last statement uses uniform continuity of $F$, together with the support of $\psi$ being close to the identity.

The thin-divisor lemmas are in [`Cover/Divisor/ThinBumps.lean:12–26`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/Divisor/ThinBumps.lean#L12-L26).

Consider an arbitrary left translate $x$ and put $z=x^{-1}y$.

Whenever $f_x(y)>0$, we have $F(z)>\kappa$, so
$$
bf_x(y)=(1-\eta)(F(z)-\kappa).
$$

It follows that
$$
\begin{aligned}
\psi(u)+bf_x(y)+\theta
&\leq2\theta+(1-\eta)(F(z)-\kappa)\\
&=(1-\eta)\left(F(z)-\frac{\kappa}{3}\right)\\
&\leq(1-\eta)F(zu)\\
&=(1-\eta)F_x(yu).
\end{aligned}
$$

This is exactly the margin needed in §6.

Every choice preceding the substitution $z=x^{-1}y$ was independent of $x$. The estimate therefore holds simultaneously for all left translates.

See [`Vanishing.lean:121–135`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Vanishing.lean#L121-L135).

## 9. Restoring the full divisor

The proof can now be completed using two estimates.

Write
$$
m_\psi=\frac{\deg\psi}{d},
\qquad A_x=\overline{S(D_x)}.
$$

### The cost at the truncated depth

The approximation estimate of §6 gives
$$
\begin{aligned}
\operatorname{lengthMod}_{\Delta_{f_x}}(A_x,Z_\psi)
&\leq
\eta^{-1}\|D_x-F_x\|_1m_\psi\\
&=\eta^{-1}\|D-F\|_1m_\psi\\
&\leq\frac{\varepsilon}{4}m_\psi.
\end{aligned}
$$

Translation invariance makes this independent of $x$.

### The cost of restoring the original depth

The limiting-depth chart preserves the relevant integrated size:
$$
\|\Delta_{D_x}-\Delta_{f_x}\|
\leq\frac{3\varepsilon}{4}.
$$

The depth-stability inequality from §3 gives
$$
\begin{aligned}
\big|
\operatorname{lengthMod}_{\Delta_{D_x}}(A_x,Z_\psi)
-
\operatorname{lengthMod}_{\Delta_{f_x}}(A_x,Z_\psi)
\big|
&\leq
\|\Delta_{D_x}-\Delta_{f_x}\|
\operatorname{relVal}(A_x,Z_\psi)\\
&\leq
\frac{3\varepsilon}{4}m_\psi.
\end{aligned}
$$

Adding the two bounds,
$$
\boxed{
\operatorname{lengthMod}_{\Delta_{D_x}}(A_x,Z_\psi)
\leq
\left(\frac{\varepsilon}{4}
+\frac{3\varepsilon}{4}\right)m_\psi
=
\varepsilon\frac{\deg\psi}{d}.
}
$$

The closing calculation appears in [`Vanishing.lean:135–150`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Vanishing.lean#L135-L150).

The two parts acquire the factor $\deg\psi/d$ for different reasons.

| Contribution | Source of the small degree factor |
|---|---|
| Exceptional-region loss at the truncated depth | Integration of the moving bump against the exceptional-region bound |
| Restoration of the original depth | Depth stability multiplied by the codimension bound for moving sections |

Both are necessary. An additive error independent of $\psi$ would generally become unbounded after normalization by its degree.

## 10. A one-dimensional illustration

Consider a single logarithmic coordinate with trivial sheet group. Take the continuous triangular profile
$$
D(y)=F(y)=\max(1-|y|,0),
\qquad y\in\mathbf R.
$$

Its degree is the area of a triangle of base $2$ and height $1$:
$$
\deg D=1.
$$

Choose
$$
\varepsilon=0.1,\qquad
\eta=0.01,\qquad
\kappa=0.01.
$$

The initial numerical requirement holds:
$$
(\deg D+\varepsilon)\eta
=1.1(0.01)=0.011
<0.0125=\frac{\varepsilon}{8}.
$$

Lowering the triangle by $\kappa$ leaves a triangle of area
$$
\deg(F-\kappa)_+=(1-\kappa)^2=0.9801.
$$

The lost area is $0.0199$, below $\varepsilon/4=0.025$.

The further multiplicative reduction gives
$$
\deg f=(0.99)^2(0.9801)=0.96059601.
$$

Thus
$$
\|D-f\|_1=0.03940399.
$$

Because $D=F$, the approximation error in §6 is zero. Conditional on the weak-curve reduction congruence and the thinness conditions, the truncated-depth reduction loss therefore vanishes exactly.

Restoring the original depth costs at most
$$
0.03940399\,\frac{\deg\psi}{d},
$$
which is already smaller than
$$
0.1\,\frac{\deg\psi}{d}.
$$

For example, if $d=1$ and a sufficiently thin admissible $\psi$ has degree $10^{-4}$, the resulting upper bound is
$$
3.940399\times10^{-6}.
$$

This example illustrates the role of the two truncations and the preservation of the moving-divisor degree factor. It supplies no independent construction of a weak curve.

## 11. Returning to the least-lattice argument

The earlier chapter needed control for every fixed reduction condition
$$
U\subseteq
t_{\rm left}(S(D))\vee t_{\rm right}(Y).
$$

The theorem reconstructed here gives, for each such $D$,
$$
\frac{d}{\deg\psi}
\operatorname{lengthMod}_{\Delta_D}
\left(\overline{S(D)},Z_\psi\right)
\longrightarrow0
$$
along the thin filter.

The tensor reduction comparison then shows that the reduced coefficient subspace associated with $Y$ belongs to the family of lattices absorbing the thin-divisor loss.

By minimality, the same least absorbing lattice lies beneath every one of these allowable reductions. This is the step used in [`JetTransfer/Curve/HarderNarasimhanLattice.lean:112–124`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/JetTransfer/Curve/HarderNarasimhanLattice.lean#L112-L124).

The quantifiers fit together even though the vanishing theorem allows the thinness threshold to depend on $D$. Each fixed divisor establishes a permanent order relation involving the same least lattice.

## 12. Boundary of the reconstruction

The argument has now been traced through four explicit source results.

| Result | Mathematical content |
|---|---|
| `lengthMod_le_of_charge` | Controls failed domination by integrating an exceptional-region bound |
| `lengthMod_le_of_near` | Converts an $L^1$ approximation into normalized reduction loss |
| `eventually_lengthMod_left_le` | Creates the required margin by lowering and rescaling the approximate divisor |
| `eventually_lengthMod_le` | Specializes the translate-uniform theorem to the original fixed divisor |

The truncation, margin, integrated exceptional-region estimate and final error calculation have been reconstructed explicitly.

The following geometric foundations are still used as inputs.

- **Reduction congruence.** `red_eq_red_const_le_far` transfers pointwise divisor domination to containment of reduced section spaces. Its proof invokes the underlying weak-curve reduction properties through the limiting geometry.
- **Local integration of reduction lengths.** The chart makes reduction length a Lipschitz functional additive on disjoint depths. The density theorem permits the local estimates to be integrated.
- **Limiting-depth compatibility.** The chart relates degree and integrated profile distance to limiting depth size and distance.
- **Section-space continuity.** The weak curve controls the change of section spaces by the integrated difference of their defining divisors.

The mathematical mechanism isolated here is that weak-curve domination gives exact containment on the well-controlled portion of a moving divisor. The exceptional portion and the cost of restoring full depth both remain proportional to its degree. Together they produce the normalized vanishing that the Harder–Narasimhan rank comparison requires.

---

*Review status: reconstructed from upstream revision `9924a353b78b2920c20fdf585ae0e302d6206451`. The one-dimensional example is conditional and illustrative. The upstream formal checks are separate from this reconstruction.*
