# Counting sections by the slopes of a limiting filtration

*Draft continuation of the [Frobenius cancellation chapter](GLN-FROBENIUS-CANCELLATION.md). Upstream source [constantterm/gln@9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). Expository reconstruction for mathematical review. The geometric foundations are used through their stated results.*

## 1. The missing bridge in the cancellation proof

The cancellation argument obtained a bound on a space of simultaneous sections. Its conclusion, however, concerned the norm of an averaged filtration formed from prime windows.

Why should the dimension of a section space tell us anything about primes?

The source answers this question through a Riemann–Roch identity. A finite collection of section conditions determines a lattice in a limiting geometric space. The Harder–Narasimhan filtration of that lattice records precisely the normalized dimension of the simultaneous section space, through an integral of its upper slopes.

The proof then identifies this filtration as the limit of normalized barycentres constructed from the distributions of Frobenius elements.

The two principal results are

- [`Dimension.val_eq`, Dimension.lean:272–277](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Dimension.lean#L272-L277), an exact identity in the limiting geometry.
- [`IsMarked.tendsto_meanAbove`, Limit.lean:44–63](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Limit.lean#L44-L63), an ordinary convergence theorem for the original models.

The distinction matters. The first theorem supplies the value of the limit. The second proves that the prime-dependent quantities actually approach it.

```text
Marked divisors and bounded filtrations
              |
    Simultaneous section space
              |
     Exact dimension identity
              |
    Slope excess of a limiting lattice
              |
   Harder–Narasimhan filtration
              |
    Limit of Frobenius barycentres
              |
     Ordinary prime-window limit
```

## 2. What counts as a section?

Fix a finite Galois extension $F/\mathbf Q$ and put
$$
K=\operatorname{Gal}(F/\mathbf Q).
$$

The underlying parameter space consists of points $(u,\kappa)$, where $u$ is a real logarithmic coordinate and $\kappa\in K$ specifies a sheet.

A divisor $D$ in this part of the source is a nonnegative integrable function on that space. Its degree is its integral, with normalized counting measure on the finite sheet group.

For example, if $D$ is the indicator of an interval of length $r$ on just one sheet, then
$$
\deg D=\frac r{|K|}.
$$

See [`IntegrableDivisors.lean:35–50`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/IntegrableDivisors.lean#L35-L50).

A weak curve of scale $d>0$ supplies an assignment
$$
D\longmapsto S(D)
$$
to subspaces of a geometric bundle $E$. Larger divisor conditions leave smaller section spaces.

There is also a coefficient bundle $W$, normalized to have dimension one, and a tensor structure $t$ combining $E$ and $W$ in a bundle $B$.

The notation $t_{\rm left}$ and $t_{\rm right}$ places a subspace of either factor inside this common ambient bundle.

### A single filtered condition

Let $y$ be a real filtration of $W$. The source defines
$$
\mathcal C(D,y)
=
\bigvee_{r\geq0}
\left[
 t_{\rm left}(S(rD))
 \wedge
 t_{\rm right}(y_{-r})
\right].
$$

Here $y_{-r}$ denotes the filtration step at $-r$. The symbols $\wedge$ and $\vee$ mean intersection and lattice join.

This formula allows a section to satisfy the condition through different combinations of divisor vanishing and filtration level. The join collects all the permitted contributions.

For a constant filtration $y=-a$, with $a\geq0$, the condition reduces to
$$
\mathcal C(D,-a)=t_{\rm left}(S(aD)).
$$

Indeed, below $r=a$ the relevant filtration step is zero, while above $r=a$ the progressively stronger section conditions are contained in $S(aD)$.

This specialization is also proved explicitly in [`Cancellation/Sections.lean:69–73`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Cancellation/Sections.lean#L69-L73).

For a finite family of conditions indexed by $i\in I$, and an auxiliary divisor $L$, write
$$
U(L)=
t_{\rm left}(S(L))
\wedge
\bigwedge_{i\in I}\mathcal C(D_i,y_i).
$$

This is the simultaneous section space whose size we want to calculate.

The definitions appear in [`Sections/Defs.lean:18–30`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/Defs.lean#L18-L30).

### Normalized dimension

The source writes $\operatorname{val}(U)$ for the dimension measure of a subspace in its metric lattice.

In the normalized ambient bundle,
$$
\operatorname{val}(\top)=1,\qquad
\operatorname{val}(\bot)=0.
$$

It obeys the modular identity
$$
\operatorname{val}(U\vee V)+\operatorname{val}(U\wedge V)
=\operatorname{val}(U)+\operatorname{val}(V).
$$

In ordinary finite-dimensional linear algebra, the model for this quantity is
$$
\operatorname{val}(U)=\frac{\dim U}{\dim B}.
$$

The source works in a broader completion where these dimensions can be real numbers. The quantity compared with the slope integral is
$$
H(L)=d\,\operatorname{val}(U(L)).
$$

Thus the curve scale $d$ restores the scale of the degree calculation.

## 3. The hypotheses of the dimension theorem

The marking consists of a finite family $(D_i,y_i,a_i)$ with the following properties.

1. Each $D_i$ is a divisor.
2. Distinct divisors have disjoint supports.
3. Each $a_i\geq0$.
4. The corresponding filtration satisfies
   $$
   -a_i\leq y_i\leq0.
   \]

The auxiliary divisor $L$ avoids every $D_i$.

The essential numerical hypothesis is
$$
\boxed{\sum_{i\in I}a_i\deg D_i\leq d.}
$$

The left side measures the maximum degree budget consumed by all the marked conditions.

The theorem also requires a weak curve, the specified tensor structure, a coefficient bundle satisfying `IsSpace`, and a system of scales tending to infinity along which the Frobenius law holds.

See [`RiemannRoch/Defs.lean:29–43`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Defs.lean#L29-L43) and [`Dimension.lean:80–119,248–277`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Dimension.lean#L80-L277).

A further regularity condition, called `IsProfile`, enters when we return from the limiting geometry to actual prime windows. It requires approximation from above and below by suitable bump functions with arbitrarily small difference in degree.

## 4. The lattice and its slopes

Let $X$ denote an admissible system of scales tending to infinity.

Each divisor $D_i$ determines a limiting depth
$$
\Delta_i=X.\operatorname{farDepth}(D_i).
$$

Each filtration $y_i$ has a corresponding filtration in the limiting coefficient bundle.

The source combines these depths and filtrations into one lattice
$$
M=\operatorname{farLat}(X,V,I,D,y).
$$

Disjointness of the divisors ensures that their limiting depths are disjoint. This is what allows the contributions of the different marked conditions to be added.

For a subspace $Y$ in the limiting bundle, the degree formula is
$$
\deg_M(Y)
=
\deg(Y)+
\sum_i
\operatorname{pairing}
\bigl(\Delta_i,\mathbf1_Y,y_i^{\rm lim}\bigr).
$$

The notation $\mathbf1_Y$ denotes the indicator filtration of $Y$.

See [`Dimension.lean:110–133`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Dimension.lean#L110-L133).

### Slope excess

Let $M_{\geq b}$ be the step at $b$ of the Harder–Narasimhan filtration of $M$.

Define
$$
E_M(b)=
\deg_M(M_{\geq b})
-b\,\operatorname{val}(M_{\geq b}).
$$

The Harder–Narasimhan variational property gives, for every eligible subspace $Y$,
$$
\deg_M(Y)-b\,\operatorname{val}(Y)
\leq E_M(b).
$$

Therefore $E_M(b)$ is the optimal excess of degree over dimension penalized at rate $b$.

In the familiar case of finitely many slopes $\lambda_k$ with normalized multiplicities $m_k$,
$$
E_M(b)=\sum_km_k(\lambda_k-b)_+.
$$

The general formulation is
$$
E_M(b)=
\int_b^\infty
\operatorname{val}(M_{\geq s})\,ds.
$$

See [`Dimension.lean:44–51`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Dimension.lean#L44-L51) and [`Ground/Slope/Integral.lean:118–156`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Ground/Slope/Integral.lean#L118-L156).

### The exact identity

With this notation, `Dimension.val_eq` states
$$
\boxed{
H(L)=E_M(\deg L-d).
}
$$

The auxiliary divisor shifts the threshold at which the upper slopes are measured. All the marked conditions have already been incorporated into $M$.

This is the mathematical heart of the chapter.

## 5. How the equality is forced

The proof of `val_eq` itself occupies only six lines. The reason is that its two inequalities have already been assembled in preceding lemmas.

There are three main steps.

### 5.1. An initial lower bound for the section dimension

For a single filtered condition, the source proves
$$
d+\deg D_i\,\operatorname{mean}(y_i)
\leq
d\,\operatorname{val}(\mathcal C(D_i,y_i)).
$$

To obtain this inequality it integrates the elementary weak-curve section lower bound against the law of the filtration. The nonpositive support of $y_i$ ensures that the divisor multipliers used in the integral are nonnegative.

See [`Dimension.lean:57–78`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Dimension.lean#L57-L78).

Using the modular dimension identity, the source intersects the conditions successively and obtains
$$
H(0)\geq
d+\sum_i\deg D_i\,\operatorname{mean}(y_i).
$$

Next set
$$
Y=M_{\geq-d}.
$$

The coefficient bundle is neutral, which gives a nonpositive intrinsic degree contribution for $Y$. Each marked pairing is bounded above by its value on the whole space, plus a correction for the missing dimension:
$$
\operatorname{pairing}(\Delta_i,\mathbf1_Y,y_i^{\rm lim})
\leq
\deg D_i\,\operatorname{mean}(y_i)
+a_i\deg D_i\bigl(1-\operatorname{val}(Y)\bigr).
$$

Summing these inequalities and using the budget hypothesis gives
$$
\deg_M(Y)
\leq
\sum_i\deg D_i\,\operatorname{mean}(y_i)
+d(1-\operatorname{val}(Y)).
$$

Adding $d\,\operatorname{val}(Y)$ to both sides,
$$
E_M(-d)
\leq
d+\sum_i\deg D_i\,\operatorname{mean}(y_i)
\leq H(0).
$$

We have established
$$
\boxed{E_M(-d)\leq H(0).}
$$

This is the point where the degree budget is essential.

The source proof is [`excess_le_val`, Dimension.lean:217–246](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Dimension.lean#L217-L246).

### 5.2. How quickly can sections disappear?

The next theorem compares the effect of adding a divisor $L'$ to the effect of raising the slope threshold.

Under its depth-overlap condition, `val_sub_le` gives
$$
H(L)-H(L+L')
\leq
E_M(b)-E_M(b+\deg L').
$$

The exact permitted range is
$$
b\leq
\deg L-d-
\operatorname{size}
\left(
\Delta_{\rm cap}\wedge\Delta_{L+L'}
\right),
$$
where the cap is the common divisor bound
$$
D_{\rm cap}=
\left(\sum_i a_i\right)\left(\sum_iD_i\right).
$$

When $L+L'$ avoids the marked divisors, the overlap term vanishes.

See [`Dimension.lean:182–215`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Dimension.lean#L182-L215).

The proof divides the added divisor into $n$ equal pieces. Put
$$
L_k=L+\frac{k}{n}L',
\qquad
h=\frac{\deg L'}{n},
\qquad
b_k=b+kh.
$$

At each stage it controls the dimension lost by adding one piece, using the Harder–Narasimhan step at $b_k$.

The source packages the comparison in the quantity
$$
G_k=H(L_k)-E_M(b_k-h).
$$

Its one-step estimate gives
$$
G_{k+1}\geq G_k.
$$

Summing over $k=0,\dots,n-1$ yields
$$
H(L)-H(L+L')
\leq
E_M(b-h)-E_M(b+\deg L'-h).
$$

Continuity of slope excess permits $n\to\infty$, proving the displayed comparison.

#### The geometric input in this step

The key estimate used for a single piece is `farRank_step_nonpos`.

The source's `farRank` measures a limiting relative codimension per unit degree of a thin divisor, with a chosen subspace $Y$ allowed on the coefficient side. Its definition uses a limsup over thin test divisors.

See [`Cover/FarFibre/Defs.lean:85–92`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Defs.lean#L85-L92).

For the relevant Harder–Narasimhan step, the source proves this quantity is nonpositive. It then combines that fact with the weak-curve comparison `relVal_le_mul_farRank` to bound the loss of sections.

The proof of nonpositivity checks compatibility with the lattice cut out by the marked divisors, controls the depth overlap, and invokes `Transfer.farRank_nonpos` using the upper slope bound of the Harder–Narasimhan quotient.

See [`Dimension.lean:138–180`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Dimension.lean#L138-L180).

This transfer theorem is one of the genuinely geometric inputs left open for deeper reconstruction.

### 5.3. The reverse inequality and the final squeeze

The source next proves
$$
H(L)\leq E_M(\deg L-d).
$$

For a threshold $b<\deg L-d$, it chooses a supplementary base divisor of degree $d$ with sufficiently small overlap with the marked depths.

Adding this supplementary divisor forces the section space to vanish by the weak curve's base-divisor vanishing property.

Applying the preceding difference estimate therefore gives
$$
H(L)\leq E_M(b)-E_M(b+d)\leq E_M(b).
$$

Letting $b$ increase to $\deg L-d$ proves the desired upper bound.

See [`val_le`, Dimension.lean:255–270](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Dimension.lean#L255-L270).

For the opposite inequality, take the difference theorem with initial divisor zero, added divisor $L$, and threshold $-d$. Since $L$ avoids the marked divisors,
$$
H(0)-H(L)
\leq E_M(-d)-E_M(\deg L-d).
$$

Rearranging,
$$
H(L)\geq
E_M(\deg L-d)+H(0)-E_M(-d).
$$

Section 5.1 proved that the final difference is nonnegative. Hence
$$
H(L)\geq E_M(\deg L-d).
$$

Together the two bounds give
$$
\boxed{d\,\operatorname{val}(U(L))=E_M(\deg L-d).}
$$

This is exactly the short closing argument in [`Dimension.val_eq`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Dimension.lean#L272-L277).

## 6. A numerical example of the dimension calculation

Consider a hypothetical limiting lattice with two slopes, each carrying normalized mass $1/2$:
$$
\lambda_1=-\frac14,\qquad
\lambda_2=-\frac34.
$$

Let the curve scale be $d=1$.

The slope excess is
$$
E_M(b)=
\frac12\left(-\frac14-b\right)_+
+
\frac12\left(-\frac34-b\right)_+.
$$

The identity predicts the following section dimensions, conditional on these slopes and the dimension theorem's hypotheses.

| $\deg L$ | Threshold $\deg L-1$ | $E_M(\deg L-1)$ | Predicted $\operatorname{val}(U(L))$ |
|---:|---:|---:|---:|
| $0$ | $-1$ | $1/2$ | $1/2$ |
| $1/4$ | $-3/4$ | $1/4$ | $1/4$ |
| $1/2$ | $-1/2$ | $1/8$ | $1/8$ |
| $3/4$ | $-1/4$ | $0$ | $0$ |

For instance, at $\deg L=1/2$, only the first slope contributes:
$$
E_M(-1/2)
=
\frac12\left(-\frac14+\frac12\right)
=\frac18.
$$

Increasing the degree from $1/4$ to $1/2$ removes normalized section dimension
$$
\frac14-\frac18=\frac18.
$$

The same number is the integral of the surviving slope mass over the threshold interval:
$$
\int_{-3/4}^{-1/2}\frac12\,ds
=\frac18.
$$

This illustrates the mechanism behind the difference inequality. It is a calculation with the formula, without assuming that a particular arithmetic representation realizes these hypothetical slopes.

## 7. Returning to moving prime data

We have an exact dimension formula for a limiting lattice. The next task is to show that its slope excess is the limit of the quantities appearing in the prime-window argument.

For a point $P=(x,\kappa)$, its frequency is $e^x$.

Each divisor $D_i$ determines a depth at $P$, assembled from the contributions of primes and their Frobenius elements. The source defines
$$
\operatorname{depthAt}(D_i,P)
=
\sum_p^{\mathrm{fin}}
V.\operatorname{chart}_p
\left(
g\mapsto
\operatorname{freq}(\phi_{p,g}^{-1}P)
D_i(\phi_{p,g}^{-1}P)
\right).
$$

In the Galois case, the translated point has logarithmic coordinate $x-\log p$ and sheet $g^{-1}\kappa$. Its frequency is $e^x/p$.

Thus the corresponding local contributions have the form
$$
\frac{e^x}{p}D_i(x-\log p,g^{-1}\kappa).
$$

The resulting barycentre is normalized by $e^{-x}$:
$$
\eta_x(\kappa)=
e^{-x}\operatorname{barycentre}
\left(
\operatorname{depthAt}(D_i,(x,\kappa)),y_i
\right)_{i\in I}.
$$

These constructions appear in [`Cover/FarFibre/Defs.lean:26–27`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Defs.lean#L26-L27) and [`RiemannRoch/Defs.lean:38–43`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Defs.lean#L38-L43).

The normalization is important. The local depths grow on the scale $e^x$, and the barycentre is divided by that same scale.

### The scalar quantity that converges

For a filtration $z$, define
$$
\operatorname{meanAbove}(z,c)
=
\operatorname{mean}(z)
-\operatorname{mean}(z\wedge c).
$$

Equivalently,
$$
\operatorname{meanAbove}(z,c)
=
\int_c^\infty\operatorname{val}(z_s)\,ds.
$$

For the Harder–Narasimhan filtration this gives
$$
\operatorname{meanAbove}(\operatorname{HN}(M),c)
=E_M(c).
$$

See [`PositivePartMean.lean:17–35`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/PositivePartMean.lean#L17-L35).

The target theorem can therefore be written
$$
\boxed{
\lim_{x\to\infty}
\operatorname{meanAbove}(\eta_x(\kappa),\deg L-d)
=
d\,\operatorname{val}(U(L)).
}
$$

The right-hand side contains no moving prime parameter.

## 8. Why ultrafilters appear

The proof must compare complicated geometric objects at increasingly large scales. The source has developed a theory of limiting bundles, depths, lattices and filtrations for this purpose.

An ultrafilter allows the proof to place all these objects in a single limiting geometry.

The key logical point is that the proof works for **every** admissible choice of sequence and ultrafilter.

### Step 1. Choose an arbitrary route to infinity

Take any sequence
$$
x_n\longrightarrow+\infty.
$$

Choose any ultrafilter $\mathcal U$ refining the eventual filter on the natural numbers.

The source defines a system of scales $X$ whose scale factors are
$$
A_n=e^{x_n}.
$$

These factors tend to infinity along $\mathcal U$.

See [`Limit.lean:49–51`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Limit.lean#L49-L51).

### Step 2. Supply the Frobenius law

The construction requires equidistribution of Frobenius data along this system of scales.

For a continuous compactly supported test function $D$, the source already has
$$
\operatorname{frobeniusSum}(D,u)
\longrightarrow\deg D
\qquad(u\to+\infty).
$$

Composing this ordinary limit with $\log A_n=x_n$ supplies the required law along $X$.

See [`Marks/FrobeniusLaw.lean:38–50`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Marks/FrobeniusLaw.lean#L38-L50) and [`Limit.lean:41–42`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Limit.lean#L41-L42).

This is stronger than merely having some sequence of scales along which the distribution behaves correctly. The argument can use the arbitrary sequence chosen in Step 1.

### Step 3. Handle the chosen sheet

The limiting construction uses the central point at logarithmic coordinate $x_n$. The theorem allows any sheet $\kappa$.

The proof right-translates all the divisors and the weak curve by $(0,\kappa)$, using
$$
(x_n,\kappa)=(x_n,1)(0,\kappa).
$$

This translation has frequency one. It preserves degree, the disjointness hypotheses, the amplitude budget and the avoidance condition.

After applying the dimension theorem to the translated data, the source simplifies the translation identities back to the original section space.

See [`Limit.lean:53–57,60–63`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Limit.lean#L53-L63).

### Step 4. Establish convergence of the filtration

The theorem `IsMarked.filtLim_etaAt` gives
$$
\eta_{x_n}(\kappa)
\longrightarrow_{\mathcal U}
\operatorname{HN}(M_X)
$$
in the source's sense of convergence between the original and limiting bundles.

There are several operations inside this statement.

First, the profile approximation hypothesis upgrades the convergence of depths for continuous compactly supported functions to the marked divisors themselves. Upper and lower bump functions squeeze the limiting depth, with the difference in their degrees tending to zero.

Second, the source identifies the lattice carrying all the finite marking data with a finite meet of the individual filtered lattices. This uses disjointness of the depths and the fact that all the input filtrations are nonpositive.

Third, convergence of these individual lattices passes to the finite meet.

Finally, the source invokes stability of the Harder–Narasimhan filtration under the corresponding bounded lattice limit.

See [`IntegrableDivisors.lean:113–170`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/IntegrableDivisors.lean#L113-L170).

The last statement has a particularly instructive normalization. If lattices $M_n$ converge to $M_X$ with the required depth bounds, the theorem gives convergence of
$$
A_n^{-1}\operatorname{HN}(M_n)
$$
to $\operatorname{HN}(M_X)$.

The filtration step at a fixed limiting threshold $a$ corresponds to the original step at $aA_n$.

See [`Ground/Limit/HarderNarasimhanLattices.lean:16–33`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Ground/Limit/HarderNarasimhanLattices.lean#L16-L33).

This is exactly the frequency normalization used in $\eta_x$.

### Step 5. Pass to the scalar observable

The source's filtration convergence contains both step convergence and a uniform square-integrability condition.

These permit passage to relative values:
$$
\operatorname{relVal}(z_n,w_n)
\longrightarrow_{\mathcal U}
\operatorname{relVal}(z,w).
$$

See [`Ground/Limit/Filtration.lean:139–141,226–228`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Ground/Limit/Filtration.lean#L139-L228).

Take the second filtration to be the constant filtration of value
$$
c=\deg L-d.
$$

We obtain
$$
\begin{aligned}
\lim_{\mathcal U}
\operatorname{meanAbove}(\eta_{x_n}(\kappa),c)
&=
\operatorname{meanAbove}(\operatorname{HN}(M_X),c)\\
&=E_{M_X}(c)\\
&=d\,\operatorname{val}(U(L)).
\end{aligned}
$$

The second equality is the Harder–Narasimhan positive-part formula. The third is `Dimension.val_eq`.

The limiting lattice $M_X$ was constructed from the chosen sequence and ultrafilter. The final scalar is expressed entirely in terms of the original fixed section data. This identifies the same scalar limit for every choice.

### Step 6. Recover an ordinary limit

The final logical step is elementary.

Suppose a real function $f(x)$ failed to approach a proposed limit $A$ as $x\to\infty$.

Then there would exist some $\epsilon>0$ and a sequence $x_n\to\infty$ such that
$$
|f(x_n)-A|\geq\epsilon
$$
for every $n$.

Every ultrafilter refining the eventual filter would retain this inequality. The ultrafilter limit could therefore never be $A$.

The source has just shown that every such sequence and ultrafilter gives the same value $A=d\,\operatorname{val}(U(L))$. This contradiction establishes ordinary convergence.

That is the purpose of the two limit reductions at the beginning of [`Limit.lean:49`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Limit.lean#L49).

## 9. Specialization to the two windows in cancellation

We can now recover the exact use of this theorem in the preceding chapter.

Take two intervals
$$
I=[u,u+1/4),\qquad
I'=[u+j\log q,u+j\log q+1/4).
$$

For each $\kappa\in K$, impose a separate marked condition on the cell $I\times\{\kappa\}$ and on the corresponding cell over $I'$.

After translating the original bounded filtrations by $-R$, all the marking filtrations lie between $-2R$ and $0$.

The degree budget is
$$
\begin{aligned}
\sum_i a_i\deg D_i
&=
|K|\left(2R\frac{1}{4|K|}\right)
+
|K|\left(2R\frac{1}{4|K|}\right)\\
&=R.
\end{aligned}
$$

The weak curve was chosen with scale $d=R$. Thus the degree budget is met with equality, independently of the size of the Galois group.

The auxiliary divisor $L$ is supported on the preceding interval and has degree
$$
\deg L=R-\frac{\tau}{4}.
$$

The threshold in the dimension identity becomes
$$
\deg L-d=-\frac{\tau}{4}.
$$

The preceding cancellation chapter proved
$$
R\,\operatorname{val}(U(L))
\leq\frac{\tau}{4}\frac{\theta}{R}.
$$

Applying the present limit theorem,
$$
\lim_{A\to\infty}
\operatorname{meanAbove}
\left(C_{2,\mathrm{translated}},-\frac{\tau}{4}\right)
\leq\frac{\tau\theta}{4R}.
$$

Since $\tau=2R-3\theta$,
$$
\frac{\tau\theta}{4R}\leq\frac{\theta}{2}.
$$

This is the precise inequality needed to obtain the eventual mean-excess bound by $\theta$, followed by the norm estimate
$$
\|C_2\|^2\leq10R\theta.
$$

The specialization from general marked divisors to interval cells is implemented in [`Limit.lean:116–176`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Limit.lean#L116-L176), with the two-window formulation in [`FiniteGeneration/RiemannRochWindows.lean:57–81`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/RiemannRochWindows.lean#L57-L81).

The proof additionally handles endpoint conventions. A marking may differ from its chosen half-open interval representative at finitely many endpoints. The source proves that the corresponding barycentres become arbitrarily close, so the limiting mean-excess calculation survives those choices.

## 10. Exactly what is uniform?

The proof contains several different layers of quantification.

| Statement | Uniformity obtained |
|---|---|
| `Dimension.val_eq` | Exact equality for any admissible marking and scale system satisfying its hypotheses |
| Frobenius-law comparison | Applies along every scale system arising from a sequence tending to infinity, for the fixed field |
| `IsMarked.tendsto_meanAbove` | Ordinary convergence for each fixed field, model, marking, auxiliary divisor and sheet |
| Cancellation degree budget | Independent of the number of sheets because each cell has degree divided by $|K|$ |
| Final cancellation tolerance | Chosen before the field, prime, power, marks and norm scale |
| Starting point for the prime-window limit | May depend on the fixed geometric and arithmetic data |

This last distinction is important when returning to the trace argument.

At each sufficiently large finite representation level, the proof constructs a new field and geometric model. It may then take the prime-window parameter sufficiently large for that particular model. The statement used by cancellation permits this order of limits.

The present argument does not supply an effective common convergence rate simultaneously over all division fields.

[Continuation: why a thin divisor detects the Harder–Narasimhan step](GLN-THIN-DIVISOR.md).

## 11. What remains to be reconstructed

The structural role of the Riemann–Roch theorem is now explicit. The proof compares the loss of normalized section dimension with the loss of slope excess, obtains an exact identity, and identifies this quantity as the limit of a scalar observable of prime-dependent filtrations.

Four deeper results remain central to an independent mathematical account.

| Input | Contribution |
|---|---|
| `Transfer.farRank_nonpos` | Controls the infinitesimal section loss using the slope bound of a limiting lattice |
| Weak-curve section and approximation properties | Supply the initial dimension estimates, vanishing for supplementary base divisors, and comparison at thin depths |
| Stability of Harder–Narasimhan filtrations | Transfers bounded lattice convergence to convergence of normalized filtrations |
| Frobenius-law and depth-limit theory | Identifies the limiting depths of the prime-weighted marking data |

The first is the most concentrated remaining geometric input to the dimension identity. Its mathematical content is the passage from an upper bound on slopes in a limiting lattice to control of how sections can disappear under a thin additional divisor.

A natural next chapter within this arithmetic lane would therefore reconstruct **the thin-divisor rank comparison used in `farRank_step_nonpos`**, distinguishing the weak-curve hypotheses from the resulting inequality. That work would continue the present argument without entering the separate cover-companion reconstruction.

---

*Review status: reconstructed from the pinned upstream sources. The numerical slope example is illustrative and conditional. This chapter does not independently repeat the upstream formal checks.*
