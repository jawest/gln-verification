# Why a thin divisor detects the Harder–Narasimhan step

*Draft continuation of the [Riemann–Roch limit chapter](GLN-RIEMANN-ROCH-LIMIT.md). Upstream source [constantterm/gln@9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451/). This chapter reconstructs the rank comparison used in the dimension identity. It treats the underlying weak-curve and limiting-bundle results as inputs.*

## 1. The question left by the dimension formula

The previous chapter established the identity
$$
H(L)=E_M(\deg L-d),
$$
where $H(L)$ is the normalized dimension of a simultaneous section space, $d$ is the curve scale, and $E_M$ is the slope excess of a limiting lattice $M$.

The central comparison was that adding a divisor cannot remove sections faster than the corresponding rise in the slope threshold removes slope excess.

What controls the loss of sections?

The source introduces a quantity called `farRank`. It measures how much of a section space remains exposed to a small additional divisor after allowing a specified subspace on the coefficient side.

The decisive result says that the appropriate Harder–Narasimhan step absorbs all of this residual rank. The remaining section loss can then be bounded by the dimension of that step.

The two principal results are [`Dimension.farRank_step_nonpos`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Dimension.lean#L138-L180) and [`Transfer.farRank_nonpos`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/JetTransfer/Curve/HarderNarasimhanLattice.lean#L106-L137).

## 2. The normalized loss measured by `farRank`

We retain the notation of the preceding chapter. A weak curve of scale $d>0$ supplies section spaces $S(D)$. A tensor structure $t$ combines the curve bundle $E$ with a coefficient bundle $W$ of normalized dimension one.

Let $U$ be a subspace of the tensor bundle, and let $Y$ be a subspace of the limiting coefficient bundle.

For two subspaces $A,B$, write
$$
\operatorname{relVal}(A,B)
=\operatorname{val}(A)-\operatorname{val}(A\wedge B).
$$

This measures the portion of $A$ removed by imposing membership in $B$.

A test divisor $\psi$ determines a section space $Z_\psi$ in the limiting curve bundle, called `farSections`. The original space $U$ has a copy $\overline U$ in the limiting tensor bundle.

Define
$$
r_\psi(U,Y)=
\operatorname{relVal}
\left(
\overline U,\,
t_{\rm left}(Z_\psi)\vee t_{\rm right}(Y)
\right).
$$

The join allows a section to survive through either the new geometric condition or membership in the permitted coefficient subspace $Y$.

The source defines
$$
\boxed{
\operatorname{farRank}(U,Y)
=
\limsup_{\psi\ {\rm thin}}
\frac{d}{\deg\psi}\,r_\psi(U,Y).
}
$$

See [`Cover/FarFibre/Defs.lean:76–91`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Defs.lean#L76-L91).

### What “thin” means

A bump is a nonnegative, continuous, compactly supported function on the space of logarithmic coordinates and sheets.

A statement holds eventually for thin divisors when there exists a radius $r>0$ such that, for every positive-degree bump $\chi$ supported within distance $r$ of the identity, the statement holds for
$$
\psi=s\chi
$$
for all sufficiently small positive $s$.

The threshold in $s$ may depend on the bump.

See [`Cover/Divisor/Defs.lean:11–25`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/Divisor/Defs.lean#L11-L25).

The weak-curve results give
$$
0\leq\operatorname{farRank}(U,Y)
\leq1-\operatorname{val}(Y).
$$

In particular,
$$
\operatorname{farRank}(U,Y)=0
$$
means precisely that for every $\varepsilon>0$, eventually along thin divisors,
$$
r_\psi(U,Y)\leq
\varepsilon\frac{\deg\psi}{d}.
$$

The residual loss is negligible compared with the degree of the test divisor.

See [`Cover/FarFibre/Rank.lean:54–88`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Rank.lean#L54-L88).

## 3. The exact Harder–Narasimhan assertion

Take a finite collection of marked divisors $D_i$ and coefficient filtrations $y_i$ satisfying

$$
D_i\geq0,\qquad
D_iD_j=0\quad(i\neq j),\qquad
-a_i\leq y_i\leq0,\qquad a_i\geq0.
$$

The disjointness condition is pointwise. Each $D_i$ is an integrable divisor.

Let
$$
U(L)=
t_{\rm left}(S(L))
\wedge
\bigwedge_i\mathcal C(D_i,y_i),
$$
where $L$ is an additional divisor and $\mathcal C$ is the filtered section condition from the previous chapter.

Let $M$ be the limiting lattice built from the marking data. Write
$$
Y_b=\operatorname{HN}(M)_{\geq b}.
$$

The proof uses a common upper bound for all marked depths,
$$
D_{\rm cap}=
\left(\sum_i a_i\right)\sum_iD_i.
$$

Put
$$
\Delta=\operatorname{farDepth}(D_{\rm cap}),
\qquad
\lambda=\operatorname{farDepth}(L),
$$
and define the overlap correction
$$
\omega=\operatorname{size}(\Delta\wedge\lambda).
$$

The full theorem is
$$
\boxed{
b\leq\deg L-\omega-d
\quad\Longrightarrow\quad
\operatorname{farRank}(U(L),Y_b)=0.
}
$$

The source states the upper bound by zero. Equality follows from the general nonnegativity theorem.

Besides the marked data, it requires a weak curve, the tensor structure, a coefficient bundle satisfying `IsSpace`, and a system of scales tending to infinity along which the specified Frobenius law holds.

Two features deserve attention.

First, $L$ may overlap the marking data. The overlap reduces the admissible threshold by $\omega$.

Second, the total degree budget
$$
\sum_i a_i\deg D_i\leq d
$$
used in the final dimension theorem is unnecessary for this particular rank estimate. It enters separately in the initial section-dimension bound.

When $L$ avoids every marked divisor, the overlap vanishes and the result becomes
$$
\operatorname{farRank}
\left(U(L),Y_{\deg L-d}\right)=0.
$$

See [`Dimension.lean:80–128,138–180,248–253`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Dimension.lean#L80-L253).

## 4. Why the overlap correction appears

The original limiting lattice $M$ records the marked section conditions. The extra divisor $L$ imposes additional vanishing.

To combine them, the source constructs the shifted lattice
$$
N=
\bigl((\Delta\wedge\lambda)-\lambda\bigr)+_{\rm lat} M.
$$

The operation $+_{\rm lat}$ denotes the source's depth translation of a lattice.

The shift is nonpositive because
$$
\Delta\wedge\lambda\leq\lambda.
$$

Its size contribution is
$$
\operatorname{size}(\Delta\wedge\lambda)
-\operatorname{size}(\lambda)
=
\omega-\deg L.
$$

Here the last equality uses the limiting-depth identity
$$
\operatorname{size}(\operatorname{farDepth}(L))=\deg L.
$$

The proof chooses a positive ambient reduction depth $\eta$ with
$$
\Delta+\lambda\leq\eta.
$$
The bounds on $M$ then place $N$ in the allowed interval of reduced lattices at depth $\eta$.

### A scalar check

Suppose for illustration that the depths were ordinary nonnegative numbers $D$ and $l$. Then
$$
\min(D,l)-l=-\max(l-D,0).
$$

If the marked conditions already account for depth $D=3$ and the extra divisor asks for depth $l=5$, the additional shift is $-2$.

If $l=2$, the shift is zero.

The source uses the corresponding lattice identity
$$
(\Delta\wedge\lambda)-\lambda
=(\Delta-\lambda)\wedge0.
$$

The correction prevents the shared depth from being charged twice.

See [`Dimension.lean:143–160`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Dimension.lean#L143-L160).

## 5. Why the shifted lattice contains the allowable reductions

The transfer theorem needs a compatibility statement about $N$.

Consider any reduced coefficient lattice $B$ at depth $\eta$ satisfying the following implication for every divisor $D$ of limiting depth at most $\eta$ and every original coefficient subspace $Y$:
$$
U(L)\subseteq
t_{\rm left}(S(D))\vee t_{\rm right}(Y)
\quad\Longrightarrow\quad
B\leq
\operatorname{red}_{\operatorname{farDepth}(D)}
(\overline Y).
$$

The required conclusion is
$$
B\leq N.
$$

Here $\overline Y$ denotes the copy of $Y$ in the limiting bundle.

This implication says that $N$ bounds every coefficient lattice compatible with all the section conditions visible through such reductions.

The proof verifies it in two parts.

### The auxiliary divisor

Since
$$
U(L)\subseteq t_{\rm left}(S(L)),
$$
the compatibility hypothesis can be applied with $D=L$ and $Y=0$.

This forces $B$ into the reduction constraint contributed by $L$.

### The marked divisors

Fix $i$ and a positive real $r$ within the common filtration bound. From the definition of the filtered section condition,
$$
\mathcal C(D_i,y_i)
=
\bigvee_{s\geq0}
\left[
t_{\rm left}(S(sD_i))
\wedge t_{\rm right}((y_i)_{-s})
\right].
$$

For every summand there are two cases.

- If $s\geq r$, then $S(sD_i)\subseteq S(rD_i)$.
- If $s\leq r$, then $(y_i)_{-s}\subseteq(y_i)_{-r}$.

Consequently,
$$
\mathcal C(D_i,y_i)
\subseteq
t_{\rm left}(S(rD_i))
\vee
t_{\rm right}((y_i)_{-r}).
$$

The compatibility hypothesis now applies with
$$
D=rD_i,\qquad Y=(y_i)_{-r}.
$$

It says that $B$ satisfies every reduction inequality needed to lie inside the filtered lattice associated with $D_i,y_i$.

The source proves separately that this collection of inequalities implies membership in the filtered lattice. Intersecting over $i$ places $B$ beneath $M$. Combining this with the auxiliary-divisor constraint places $B$ beneath the shifted lattice $N$.

See [`Dimension.lean:29–42,161–176`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Dimension.lean#L29-L176).

This is the concrete reason the original section conditions determine the coefficient-side lattice used in the rank argument.

## 6. The transfer theorem

The general theorem `Transfer.farRank_nonpos` now takes over.

It starts with the positive reduction depth $\eta$, the reduced lattice $N$, the section space $U$, and a coefficient subspace $H$ in the limiting bundle.

It assumes the compatibility implication just established and an upper bound on the slopes of the quotient above $H$:
$$
\operatorname{SlopesLE}(\deg_N,H,\top,-c),
\qquad c>d.
$$

In ordinary slope language, every eligible subspace $H'$ containing $H$ satisfies
$$
\deg_N(H')-\deg_N(H)
\leq
-c\bigl(\operatorname{val}(H')-\operatorname{val}(H)\bigr).
$$

The conclusion is
$$
\operatorname{farRank}(U,H)\leq0.
$$

See [`JetTransfer/Curve/HarderNarasimhanLattice.lean:106–110`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/JetTransfer/Curve/HarderNarasimhanLattice.lean#L106-L110).

The strict inequality $c>d$ provides a positive gap. That gap is the numerical resource used to convert control of reductions into control of the original sections.

### 6.1. The least lattice absorbing the reductions

For a thin divisor $\psi$, write $Z_\psi$ for its limiting section space and
$$
m_\psi=\frac{\deg\psi}{d}.
$$

For sufficiently thin $\psi$, the weak-curve calculation gives
$$
\operatorname{relVal}(\top,Z_\psi)=m_\psi.
$$

The source constructs a least reduced coefficient lattice $B_*$ with the following property. A reduced lattice $B$ contains $B_*$ exactly when, for each $\epsilon>0$, eventually
$$
\operatorname{relVal}
\left(
\operatorname{red}_\eta(\overline U),
\operatorname{red}_\eta(t_{\rm left}Z_\psi)
\vee t_{\rm lat}(E^\circ,B)
\right)
\leq\epsilon m_\psi.
$$

The quantity on the left measures the loss after reduction at the fixed depth $\eta$.

The existence proof is worth noting. It shows that the lattices satisfying this asymptotic inequality form a nonempty set closed under intersection and metric limits.

Closure under intersection follows from subadditivity of relative dimension loss. Closure under limits follows from an estimate of the form
$$
m_\psi(B)\leq
m_\psi(B')+
\operatorname{size}(\eta)
\,\operatorname{relVal}(B',B)
\,\operatorname{relVal}(\top,Z_\psi).
$$

The final factor is essential. It means that perturbing $B$ has a cost proportional to the thin divisor's own codimension. The estimate remains useful after division by $m_\psi$.

Completeness then provides the least lattice.

See [`HarderNarasimhanLattice.lean:32–64`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/JetTransfer/Curve/HarderNarasimhanLattice.lean#L32-L64).

### 6.2. Why this least lattice lies beneath $N$

Suppose the original section space satisfies a condition
$$
U\subseteq t_{\rm left}(S(D))\vee t_{\rm right}(Y).
$$

The weak-curve vanishing theorem gives, for fixed $D$ and every $\epsilon>0$, eventually
$$
\operatorname{lengthMod}_{\operatorname{farDepth}(D)}
\left(\overline{S(D)},Z_\psi\right)
\leq\epsilon m_\psi.
$$

See [`Cover/FarFibre/Vanishing.lean:148–150`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Vanishing.lean#L148-L150).

The reduction comparison `relVal_red_le_lengthMod` transports this estimate to the tensor bundle. It shows that the reduction of $\overline Y$ satisfies the absorption property defining $B_*$.

By minimality,
$$
B_*\leq
\operatorname{red}_{\operatorname{farDepth}(D)}(\overline Y).
$$

This holds for every applicable pair $D,Y$. The compatibility implication of §5 therefore gives
$$
B_*\leq N.
$$

Since $N$ contains the least absorbing lattice, the reduction loss associated with $N$ is itself
$$
o(m_\psi).
$$

See [`HarderNarasimhanLattice.lean:66–71,112–124`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/JetTransfer/Curve/HarderNarasimhanLattice.lean#L66-L124).

The construction of $B_*$ also resolves a quantifier issue. The vanishing estimate can have different eventual thresholds for different fixed divisors $D$. The proof uses each estimate to establish an order relation involving the same $B_*$, avoiding a simultaneous uniform threshold over all $D$.

## 7. The slope gap converts reduction loss into rank zero

We now know that the reduced section loss is negligible. Why does that imply the same statement before reduction?

The source uses a slope inequality together with a weak-curve approximation to $Z_\psi$.

For every small $e>0$, sufficiently thin divisors admit a subspace $A_\psi$ satisfying
$$
\operatorname{dist}(A_\psi,Z_\psi)\leq e m_\psi
$$
and
$$
\operatorname{SlopesLE}(\deg,A_\psi,\top,d+e).
$$

See [`Cover/FarFibre/Fibre.lean:13–19,74–99`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Fibre.lean#L13-L99).

The coefficient-side quotient has slopes at most $-c$. The corresponding tensor quotient therefore has slopes at most
$$
(d+e)-c.
$$

Choose
$$
\rho=\frac{c-d}{2}>0
$$
and take $e\leq\rho$. Then
$$
(d+e)-c\leq-\rho.
$$

The source proves the estimate
$$
\boxed{
\rho\,r_\psi(U,H)
\leq
m_\psi(N)
+
\bigl(\rho+\operatorname{size}(\eta)\bigr)
\operatorname{dist}(A_\psi,Z_\psi),
}
$$
where $m_\psi(N)$ is the reduced loss controlled in §6.

This is the theorem `mul_relVal_le_of_fibre`. Its proof combines a slope estimate for reductions, the tensor product slope bound, a Liouville-type lattice inequality, and triangle inequalities controlling the replacement of $A_\psi$ by $Z_\psi$.

See [`HarderNarasimhanLattice.lean:73–100`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/JetTransfer/Curve/HarderNarasimhanLattice.lean#L73-L100).

### Worked inequality

Given any desired normalized error $\varepsilon>0$, choose
$$
0<e\leq
\min\left\{
\rho,\,
\frac{\rho\varepsilon}
{1+\rho+\operatorname{size}(\eta)}
\right\}.
$$

For sufficiently thin divisors, both
$$
m_\psi(N)\leq e m_\psi
$$
and
$$
\operatorname{dist}(A_\psi,Z_\psi)\leq e m_\psi
$$
hold.

Substitution gives
$$
\begin{aligned}
\rho\,r_\psi(U,H)
&\leq
e m_\psi+
(\rho+\operatorname{size}(\eta))e m_\psi\\
&=
e(1+\rho+\operatorname{size}(\eta))m_\psi\\
&\leq\rho\varepsilon m_\psi.
\end{aligned}
$$

Dividing by $\rho>0$,
$$
r_\psi(U,H)\leq\varepsilon\frac{\deg\psi}{d}.
$$

For example, take
$$
d=2,\qquad c=4,\qquad
\operatorname{size}(\eta)=3,\qquad
\varepsilon=0.01.
$$

Then $\rho=1$, and choosing $e=0.002$ gives
$$
r_\psi(U,H)\leq
0.002(1+1+3)m_\psi
=0.01m_\psi.
$$

Since $\varepsilon$ was arbitrary,
$$
\operatorname{farRank}(U,H)=0.
$$

This reconstructs the final quantitative argument in [`HarderNarasimhanLattice.lean:125–137`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/JetTransfer/Curve/HarderNarasimhanLattice.lean#L125-L137).

## 8. Reaching the exact Harder–Narasimhan threshold

We can now explain why `farRank_step_nonpos` has a weak inequality in its hypothesis even though the transfer theorem requires a strict slope gap.

Suppose
$$
b\leq\deg L-\omega-d.
$$

Choose any $a<b$ and take
$$
H=Y_a=\operatorname{HN}(M)_{\geq a}.
$$

The Harder–Narasimhan property says that the quotient above $Y_a$ has slopes at most $a$ for the lattice $M$.

After the shift from §4, its slopes for $N$ are at most
$$
a+\omega-\deg L.
$$

Define
$$
c=\deg L-\omega-a.
$$

Since $a<b$,
$$
c>\deg L-\omega-b\geq d.
$$

The transfer theorem therefore applies, giving
$$
\operatorname{farRank}(U(L),Y_a)=0
\qquad(a<b).
$$

To reach $b$ itself, use the general comparison
$$
\operatorname{farRank}(U,Y_b)
\leq
\operatorname{farRank}(U,Y_a)
+\operatorname{relVal}(Y_a,Y_b).
$$

The first term vanishes, while the second is bounded by
$$
\operatorname{dist}(Y_a,Y_b).
$$

The source's Harder–Narasimhan filtration is continuous from below in the required step topology. Thus
$$
\operatorname{dist}(Y_a,Y_b)\longrightarrow0
\qquad(a\uparrow b).
$$

We conclude
$$
\boxed{\operatorname{farRank}(U(L),Y_b)=0.}
$$

See [`Dimension.lean:138–143,177–180`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Dimension.lean#L138-L180) and [`Rank.lean:88–92`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Rank.lean#L88-L92).

The proof never needs a uniform positive gap as $a$ approaches $b$. It proves rank zero separately at each $a<b$, then uses continuity.

## 9. The actual section-loss bound

Zero residual rank still permits sections to disappear when an additional divisor is imposed.

The general weak-curve comparison states that for divisors $L,D$, a section subspace $U$, and a limiting coefficient subspace $Y$,
$$
\boxed{
d\,\operatorname{relVal}
\left(
U\wedge t_{\rm left}(S(L)),
t_{\rm left}(S(L+D))
\right)
\leq
\deg D\,
\bigl(\operatorname{val}(Y)+\operatorname{farRank}(U,Y)\bigr).
}
$$

See [`Cover/FarFibre/Rank.lean:127–139`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Rank.lean#L127-L139).

This theorem converts an infinitesimal thin-divisor estimate into a bound for an arbitrary added divisor. Its proof uses approximation of $D$ by a sum of translated thin bumps, bounds the section loss one bump at a time, and controls the total approximation error.

The underlying approximation and induction are in [`Cover/FarFibre/Specialisation.lean:90–122`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Specialisation.lean#L90-L122).

Apply the comparison with $U=U(L)$ and $Y=Y_b$. The new rank result gives
$$
d\bigl(
\operatorname{val}(U(L))
-\operatorname{val}(U(L+D))
\bigr)
\leq\deg D\,\operatorname{val}(Y_b).
$$

In the previous chapter's notation,
$$
\boxed{
H(L)-H(L+D)
\leq
\deg D\,\operatorname{val}
\bigl(\operatorname{HN}(M)_{\geq b}\bigr),
}
$$
whenever the stated threshold condition holds at $L$.

For instance, if the permitted coefficient step has normalized dimension $1/3$ and the added divisor has degree $0.06$, then
$$
H(L)-H(L+D)\leq0.02.
$$

The residual rank contributes zero. The permitted step accounts for the remaining possible loss.

This is exactly the estimate inserted into the subdivision argument in [`Dimension.lean:201–215`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Dimension.lean#L201-L215). Summing and passing to the limit recovers the comparison with slope excess used in `Dimension.val_eq`.

[Continuation: from Frobenius congruence to containment of limiting sections](GLN-FROBENIUS-CONGRUENCE.md), via [fixed-divisor vanishing](GLN-FIXED-DIVISOR-VANISHING.md).

## 10. What has been reconstructed

The argument now has a definite chain of mathematical implications.

```text
Original filtered section conditions
                 |
    Compatible reduced lattices lie
    beneath the shifted lattice N
                 |
     Thin-divisor vanishing estimate
                 |
       Negligible reduced loss
                 |
    Tensor slope gap and fibre approximation
                 |
       Negligible original loss
                 |
       farRank(U(L),Y_b) = 0
                 |
   Section loss ≤ degree × step dimension
                 |
      Riemann–Roch dimension identity
```

The proof uses several substantial results whose own derivations remain separate mathematical work.

| Input | Role |
|---|---|
| Weak-curve vanishing for thin divisors | Makes the reduction loss negligible for each fixed divisor constraint |
| Approximation by fibres with controlled quotient slopes | Supplies a geometric subspace close enough to the thin section space |
| Tensor-product slope bound and lattice Liouville inequality | Convert the strict slope gap into a quantitative bound before reduction |
| Harder–Narasimhan step continuity | Extends the strict-gap argument to the limiting threshold |
| Approximation by translated thin divisors | Extends the infinitesimal comparison to arbitrary added divisors |

The most important new point is that the source constructs a least absorbing lattice before invoking the slope argument. This turns a collection of separately eventual reduction estimates into a single coefficient-side constraint. The strict slope gap then forces the normalized residual loss to vanish.

A useful continuation within this arithmetic lane would examine the **fixed-divisor vanishing estimate `eventually_lengthMod_le`**, especially how it obtains an error proportional to $\deg\psi/d$ for every fixed divisor. That would expose the geometric input on which the least-lattice argument depends, while keeping the separate cover-companion construction outside this chapter.

---

*Review status: source reconstruction at upstream `9924a353b78b2920c20fdf585ae0e302d6206451`. Numerical examples illustrate the inequalities. No independent replay was performed for this exposition.*
