# Arithmetic normalization of a geometric Galois representation

*Draft chapter for the [proof guide](GLN-PROOF-GUIDE.md), Galois-to-automorphic direction. Source revision [9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451).*

## 1. The problem this chapter solves

Let $F$ be a number field, let $\ell$ be a prime, and consider an irreducible representation
$$
\rho:G_F\longrightarrow \mathrm{GL}_n(\overline{\mathbf Q}_\ell),
\qquad n>0.
$$

Suppose that $\rho$ is continuous, unramified outside a finite set of places, and de Rham at every place above $\ell$.

The next stage of the reciprocity proof requires much more information than these hypotheses immediately provide. It requires a system of Frobenius eigenvalues which can be regarded as algebraic numbers in a common number field, whose absolute values are controlled at every complex embedding.

The source establishes the following intermediate result.

There exist nonnegative integers $m,w$, a number field $E$, an embedding $j:E\hookrightarrow\overline{\mathbf Q}_\ell$, a finite set $S$ of places of $F$, and polynomials $P_v\in E[X]$ for $v\notin S$, with the following properties.

1. The polynomial $P_v$ is monic of degree $n$, and all its coefficients are algebraic integers.
2. Writing $q_v$ for the residue cardinality and $\phi_v$ for geometric Frobenius,
   $$
   j(P_v)=\det\bigl(X-q_v^m\rho(\phi_v)\bigr).
   \]
3. For every embedding $\sigma:E\hookrightarrow\mathbf C$, every root $\alpha$ of $\sigma(P_v)$ satisfies
   $$
   |\alpha|=q_v^{w/2}.
   \]

Equivalently, the representation
$$
\rho'=\rho\otimes\chi_\ell^{-m}
$$
has integral Frobenius polynomials and is pure of weight $w$.

The precise polynomial conclusion is in [DeRham/Purity/Main.lean:57–74](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Purity/Main.lean#L57-L74). Its conversion to the arithmetic trace used in automorphic descent is in [CMFields/Geometric.lean:15–36](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/Geometric.lean#L15-L36).

**This is a major mathematical assertion in its own right.** The passage from local de Rham conditions to global algebraicity, integrality and purity contains much of the difficulty of this direction of reciprocity.

---

## 2. Frobenius conventions and a control calculation

The source's `Primes.IsFrobenius p φ` means that $\phi^{-1}$ acts on the residue field by $x\mapsto x^p$. Thus $\phi$ is geometric Frobenius.

The cyclotomic character consequently satisfies
$$
\chi_\ell(\phi_v)=q_v^{-1}.
$$
It follows that
$$
\rho'(\phi_v)=q_v^m\rho(\phi_v).
$$

The convention is established in [AbsoluteFrobenius.lean:13–14](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Primes/AbsoluteFrobenius.lean#L13-L14) and [TateTwist.lean:35–45](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Purity/TateTwist.lean#L35-L45).

### A finite-image character times a cyclotomic power

Take $F=\mathbf Q$, and let $\eta$ be the quadratic character belonging to $\mathbf Q(i)$. Consider
$$
\rho=\eta\chi_\ell^2.
$$

For odd $p\ne\ell$,
$$
\rho(\phi_p)=\eta(p)p^{-2}.
$$

Choose $m=2$. Then $\rho'=\eta$, and we can take $w=0$.

| Prime | Original geometric Frobenius eigenvalue | Twisted eigenvalue | $P_p(X)$ |
|---|---:|---:|---|
| 5 | $1/25$ | $1$ | $X-1$ |
| 7 | $-1/49$ | $-1$ | $X+1$ |
| 13 | $1/169$ | $1$ | $X-1$ |

All the twisted roots are algebraic integers of absolute value one.

The choice of $m$ is not unique. Increasing it by one increases $w$ by two. The intrinsic weight of the original representation is therefore
$$
W=w-2m.
$$

For this example $W=-4$, exactly as the original eigenvalue formula predicts.

The unitary normalization used for the automorphic construction is independent of the choice of sufficient twist:
$$
q_v^{-w/2}\rho'(\phi_v)
=q_v^{m-w/2}\rho(\phi_v).
$$

This calculation checks the sign of both twists in the final reciprocity theorem.

---

## 3. The actual dependency chain

The source separates the normalization into several logically distinct stages.

```text
Irreducible geometric representation over F
    │
    ├── Represent its trace by integral matrix coefficients over Q
    ├── Use de Rham periods to find a sufficient twist
    │
    ▼
Integral ℓ-adic lattice with controlled periods
    │
    ├── Moving-family theorem
    ├── Finite-generation and size theorem
    ├── Algebraicity of Frobenius power traces
    ├── Common denominators and removal of poles
    │
    ▼
Small algebraic-integer traces outside a sparse set
    │
    ├── UPlus and quantitative trace-growth theory
    ├── Exterior powers and largest exponents
    ├── Separation into pure weight blocks
    │
    ▼
Arithmetic trace decomposition over Q
    │
    ├── Restriction to G_F
    ├── Extraction of the irreducible constituent
    ├── Recovery of characteristic polynomials
    │
    ▼
Pure, integral arithmetic twist of the original representation
```

The short assembly theorem is [DeRham/Main.lean:11–24](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Main.lean#L11-L24).

Its brevity conceals two substantial constructions. The first proves arithmetic control of integral lattices. The second extracts purity from that control.

## 4. Replacing the original representation by an integral lattice

The source starts by passing from the representation over $F$ to an auxiliary integral representation over $\mathbf Q$.

It constructs a continuous homomorphism
$$
M:G_{\mathbf Q}\longrightarrow M_N(\mathbf Z_\ell)
$$
which is unramified at all sufficiently large rational primes. The original trace, restricted to $G_F$, belongs to the $\overline{\mathbf Q}_\ell$-linear span of the matrix coefficients of $M$.

Explicitly, there are coefficients $c_{ij}$ such that
$$
\operatorname{tr}\rho(g)=\sum_{i,j}c_{ij}M(g)_{ij},
\qquad g\in G_F.
$$

The proof obtains a finite local coefficient field, restricts scalars, extends coefficient functions through induction to the rational absolute Galois group, and retains the de Rham condition on those functions.

See [Kummer/DeRhamLattice.lean:109–141](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Kummer/DeRhamLattice.lean#L109-L141).

This construction explains why the next theorem can be stated entirely over $\mathbf Q$. Information about the original field survives in the distinguished subspace of matrix coefficients.

It is important that the conclusion concerns the **span of matrix coefficients**. The original representation need not equal the full auxiliary lattice after restriction to $G_F$.

## 5. How the de Rham condition supplies a twist

The source works with spaces of coefficient functions admitting period realizations.

For a nonnegative integer $b$, the condition `WeightsIn b M` requires each coefficient function $f$ of $M$ to have both of the following properties:

- $f$ admits a realization using positive de Rham periods.
- The function $g\mapsto\nu(g)^b f(g^{-1})$ also admits such a realization.

Here $\nu$ denotes the norm character used in this part of the source, with $\nu(\phi_p)=p$ at good geometric Frobenius elements.

This is the exact definition in [Kummer/Weights.lean:90–115](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Kummer/Weights.lean#L90-L115).

The period argument proves two eventual statements. First, multiplying by a sufficiently high power of the norm character places all the coefficient functions in the positive-period space. Second, after this has been accomplished, a sufficiently large $b$ controls the corresponding dual coefficient functions as well.

The proof uses the cyclotomic period and the finiteness of the set of matrix entries. See [Weights.lean:180–193](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Kummer/Weights.lean#L180-L193).

The integer $b$ is an auxiliary bound on the period conditions. The eventual purity weight $w$ is determined later.

---

## 6. The central lattice theorem

The theorem `DeRham.latticesAreIntegral` is the key transition from local period information to arithmetic restrictions on Frobenius traces.

Its precise statement is [ReductionToIntegrality.lean:15–18](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Kummer/ReductionToIntegrality.lean#L15-L18).

Suppose $M$ is a continuous integral lattice representation of $G_{\mathbf Q}$, unramified from some point onwards, and satisfying `WeightsIn b M` for $b>0$.

Then the sequence
$$
a_p=p^b\operatorname{tr}M(\phi_p^{-1})
$$
has the property `AreSmallIntegers`.

### What `AreSmallIntegers` means

There are a number field $E$, a fixed embedding $E\hookrightarrow\mathbf Q_\ell$, an exceptional set $B$ and a real number $c<1$ such that, for sufficiently large $X$,
$$
\#\{p\in B:p\le X\}\le X^c.
$$

For every $\varepsilon>0$, and all sufficiently large primes $p\notin B$, the value $a_p$ is the image of an algebraic integer $u_p\in\mathcal O_E$ with
$$
\max_{\sigma:E\hookrightarrow\mathbf C}|\sigma(u_p)|
\le \exp(p^\varepsilon).
$$

See [Purity/Defs.lean:7–24](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Purity/Defs.lean#L7-L24).

Two distinctions matter here.

First, integrality in $\mathbf Z_\ell$ alone is much weaker than being the image of an algebraic integer in a fixed number field. Second, the theorem still allows infinitely many exceptional primes and gives a coarse upper bound on the complex sizes. The exact weight and finite exceptional set are obtained later.

### Recovering the desired trace

The theorem initially controls inverse Frobenius traces. Apply it instead to the twisted dual lattice
$$
M^\star(g)=\nu(g)^bM(g^{-1})^{\mathsf T}.
$$

The period condition was designed to survive this operation. At geometric Frobenius,
$$
\begin{aligned}
p^b\operatorname{tr}M^\star(\phi_p^{-1})
&=p^b\nu(\phi_p^{-1})^b
  \operatorname{tr}M(\phi_p)^{\mathsf T}\\
&=\operatorname{tr}M(\phi_p).
\end{aligned}
$$

After reinstating the earlier shift to positive periods, the conclusion is that for some $t\geq0$,
$$
p^t\operatorname{tr}M(\phi_p)
$$
is a sequence of small algebraic integers.

The calculation appears in [ReductionToIntegrality.lean:38–57](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Kummer/ReductionToIntegrality.lean#L38-L57).

## 7. Inside the lattice theorem

The proof of `latticesAreIntegral` calls two large constructions and a separate integrality argument.

| Construction | Mathematical role |
|---|---|
| `Moving.eventually_moves` | Produces families of finite-level data with quantitative movement properties |
| `Generation.hasCurves` | Supplies a polynomial bound on the complexity of Frobenius power traces |
| `HasLocalTheorem.areSmallIntegers` | Converts these two controls into algebraicity, bounded denominators and integrality |

The first two use `Traces.UPlus`, discussed below.

The interface is [Integrality/Main.lean:30–50](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Integrality/Main.lean#L30-L50). The implementation augments the lattice with trivial summands to make its rank prime to $\ell$. The contributions from those summands are subsequently subtracted.

### 7.1. A single algebraic framework for the traces

The finite-generation argument constructs an algebraic structure $O$ with finitely many polynomial variables and a finite family of basis elements. The multiplication law of those elements is expressed over the polynomial ring.

The quantitative conclusion is that there is a constant $C$ such that
$$
q^j\le2^x
\quad\Longrightarrow\quad
\text{the size of }\operatorname{tr}M(\phi_q^j)
\text{ in }O\text{ is at most }(x+2)^C.
$$

The size condition bounds the complexity of polynomial numerators and denominators representing multiplication by the trace.

See [Size/Order.lean:9–18](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Traces/Size/Order.lean#L9-L18), [Size/TraceField.lean:12–18](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Traces/Size/TraceField.lean#L12-L18), and [FiniteGeneration/Main.lean:55–103](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Main.lean#L55-L103).

This is stronger than separate bounds on isolated traces. The common algebraic framework is what permits the proof to compare different primes and powers.

### 7.2. A concrete mechanism for excluding transcendental traces

One particularly instructive argument can be extracted from the source in elementary algebraic terms.

Suppose a particular Frobenius power trace $a$ were transcendental over $\mathbf Q$. The construction of small trace models produces arbitrarily advanced stages in which a distinguished polynomial variable $X_0$ satisfies
$$
\theta(X_0)(1+\ell a)=1.
$$

See [SmallTraceModel/Existence.lean:90–108](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Algebraic/SmallTraceModel/Existence.lean#L90-L108).

Formally, this makes $a$ behave like the rational function
$$
a=\frac{1-X_0}{\ell X_0}.
$$

It has a pole along $X_0=0$.

The separate regularity argument shows that sufficiently advanced stages have a positive integer $J$ and a nonzero polynomial $g$, with
$$
\deg_{X_0}g<J,
$$
for which $g a^J$ is integral over the polynomial coefficient ring.

Now substitute the displayed expression for $a$. Integrality forces
$$
X_0^J\mid g(1-X_0)^J.
$$

Since $X_0$ and $1-X_0$ are coprime, this implies
$$
X_0^J\mid g.
$$

That is impossible for a nonzero polynomial of $X_0$-degree less than $J$.

The final contradiction is exactly [PolesOfPowers.lean:192–204](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Algebraic/Poles/PolesOfPowers.lean#L192-L204). The result asserting algebraicity of every good Frobenius power trace is [Algebraic/Main.lean:30–56](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Algebraic/Main.lean#L30-L56).

This gives a genuine mathematical explanation of one of the proof's key mechanisms. A hypothetical transcendental trace permits the construction of a controlled pole, while the surrounding arithmetic structure prevents the pole from existing.

### 7.3. From algebraicity to integrality

Having proved algebraicity, the source places the traces in a common number field and obtains simultaneous height bounds.

The moving-family argument then gives common denominators for traces in windows of primes. The estimates distinguish a common factor $D$ from prime-dependent residual factors $d_p$, with a power saving in the weighted sum of $\log d_p$.

See [ModerateHeights.lean:124–145](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Integrality/Poles/ModerateHeights.lean#L124-L145) and [CommonDenominators.lean:43–68](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Integrality/CommonDenominators.lean#L43-L68).

A useful final lemma states that, for a fixed rank and a fixed finitely generated additive subgroup $A$ of a characteristic-zero field, there exists $J$ such that
$$
\operatorname{tr}(B^j)\in A\quad(1\leq j\leq J)
$$
forces $\operatorname{tr}(B)$ to be an algebraic integer.

The proof obtains this through the power sums of the eigenvalues. It establishes bounded algebraic degree and a common denominator, then uses sufficiently many powers to force integrality.

See [Traces/Integrality/Main.lean:14–34](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Traces/Integrality/Main.lean#L14-L34) and [PowerSums.lean:142–155](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Traces/Integrality/PowerSums.lean#L142-L155).

The proof applies this lemma simultaneously outside the exceptional set produced by the denominator estimates. In fact, the final exceptional-set calculation in [NoPoles.lean:138–160](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Integrality/Poles/NoPoles.lean#L138-L160) uses the exponent $1/2$.

---

## 8. From small integral traces to purity

The lattice theorem has produced a twisted trace with controlled arithmetic size. We still have to explain why its irreducible constituents possess exact weights.

The source studies a largest growth exponent $\kappa$. Its defining conditions include the following two assertions.

For every sufficiently good Frobenius element and every corresponding eigenvalue,
$$
|\sigma(\alpha)|\le p^\kappa
$$
at every complex embedding.

If $\kappa>0$, equality is attained by some eigenvalue and embedding on a dense set of Frobenius elements, even after excluding any prescribed finite set of bad primes.

These are the conditions of [LargestExponent.lean:17–23](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Traces/Purity/LargestExponent.lean#L17-L23).

The source proves existence of such a rational exponent using its trace-growth and deficiency results. Those results consume the small-integral-trace hypothesis and `UPlus`.

The argument is then applied to exterior powers. If $\alpha_1,\ldots,\alpha_N$ are the eigenvalues, the eigenvalues of the $j$-th exterior power are
$$
\alpha_{i_1}\cdots\alpha_{i_j}.
$$

Taking logarithms converts the bounds on exterior powers into bounds on sums of individual logarithmic sizes. The source combines their attainment properties with the symmetry of the eigenvalues within an irreducible block. It concludes that each block has a single rational exponent $e$, valid across good primes and complex embeddings.

The detailed reduction appears in [Purity/Weights.lean:99–165](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Traces/Purity/Weights.lean#L99-L165).

### Why twice the exponent is an integer

Once one has established a common rational exponent, the last step admits a relatively elementary explanation.

Let $t$ be a nonzero pure trace block. At a good rational prime $p$, suppose its eigenvalues satisfy
$$
|\sigma(\alpha_i)|=p^e.
$$

Then
$$
\overline{\sigma(\alpha_i)}
=p^{2e}\sigma(\alpha_i^{-1}),
$$
and therefore
$$
\overline{\sigma(t(\phi_p))}
=p^{2e}\sigma(t(\phi_p^{-1})).
$$

Choose $p$ outside the finitely many primes ramified in the compositum of the coefficient field and its complex conjugate, with $t(\phi_p)\ne0$. The existence of such a prime follows from continuity, nonvanishing at the identity and Frobenius density.

The displayed identity places $p^{2e}$ in that fixed number field.

Write $2e=a/b$ in lowest terms, with $b>0$. For a place $\mathfrak p$ of the coefficient field over this unramified prime,
$$
b\,\operatorname{ord}_{\mathfrak p}(p^{a/b})
=a.
$$
The valuation is integral, so $b\mid a$. Hence $b=1$.

It follows that $2e$ is an integer. Integrality of the nonzero eigenvalues also forces $e\geq0$. Thus
$$
w=2e\in\mathbf N.
$$

This is the argument in [WeilNumbers.lean:159–182](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Traces/Purity/WeilNumbers.lean#L159-L182) and [Weights.lean:73–92](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Traces/Purity/Weights.lean#L73-L92).

The resulting decomposition has the form
$$
\operatorname{tr}M=\sum_{w\in W}t_w,
$$
where $W$ is finite and each $t_w$ is an arithmetic trace of weight $w$, outside a common finite set of bad primes.

See [Weights.lean:193–212](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Traces/Purity/Weights.lean#L193-L212).

## 9. Recovering the original representation over $F$

Return to the original irreducible representation. Its twisted trace belongs to the coefficient space of the auxiliary lattice restricted to $G_F$.

The decomposition of the lattice trace into arithmetic weight blocks remains a trace decomposition after restriction. The source applies an irreducible-constituent separation lemma.

If an irreducible trace belongs to the matrix-coefficient span of a representation, then it occurs among that representation's irreducible constituents. Otherwise, linear independence of the corresponding coefficient spaces would separate the desired trace from the entire span.

Consequently, the original twisted trace occurs in a single arithmetic weight block.

See [Constituent.lean:102–126](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Purity/Constituent.lean#L102-L126) and [Purity/Main.lean:18–55](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Purity/Main.lean#L18-L55).

The arithmetic-trace condition contains rationality of all relevant power traces in a common finite extension of $\mathbf Q$, together with integrality and exact complex modulus of the eigenvalues. From these data the source recovers Frobenius characteristic polynomials over a number field.

The final calculation is [FrobeniusPolynomials.lean:161–176](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Purity/FrobeniusPolynomials.lean#L161-L176).

We have now obtained the arithmetic normalization stated at the beginning of the chapter.

---

## 10. The independent inputs and the remaining exposition gap

### The exact role of `UPlus`

One central dependency needs to be named explicitly.

The proposition `Traces.UPlus` asserts the existence of a uniform constant and auxiliary models for finite Galois extensions of $\mathbf Q$, subject to specified bounds on the ramified primes and logarithmic root discriminant.

These models must reproduce Frobenius probability laws exactly. They must also satisfy quantitative fibre approximation estimates for finite permutation actions and designated points.

The definition is [UPlusStatement.lean:9–16](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Traces/UPlusStatement.lean#L9-L16). The actual approximation inequalities are in [Model.lean:161–172](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Traces/Model.lean#L161-L172).

The source supplies `uPlus` through the existence of fibres, registers and auxiliary curves in [WeightZeroFiniteImage.lean:7–14](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/WeightZeroFiniteImage.lean#L7-L14).

This is an independent mathematical construction. Describing it simply as Chebotarev density would omit the quantitative fibre assertions which the argument actually consumes.

### Status of the reconstruction

| Input or transition | Status in this chapter |
|---|---|
| Frobenius and Tate-twist conventions | Checked against definitions and a rank-one control |
| Integral coefficient lattice over $\mathbf Q$ | Construction and precise output traced |
| Eventual positivity of period coefficients | Reduction identified |
| `DeRham.latticesAreIntegral` | Exact hypotheses, exceptional set and conclusion identified |
| Moving families and polynomial size bounds | Principal constructions located |
| Exclusion of a transcendental Frobenius trace | Key pole contradiction reconstructed |
| Uniform denominator and integrality argument | Intermediate mathematical assertions traced |
| Rational exponent to integral weight | Explicit proof reconstructed |
| Restriction and constituent extraction | Argument traced |
| `UPlus` and the underlying auxiliary models | Independent foundation requiring further exposition |
| Largest-exponent attainment and block symmetry | Independent quantitative argument requiring further exposition |

**The principal gap in the human-readable proof is between controlled de Rham periods and the quantitative moving-family and finite-generation estimates.** The source invokes the constructions at [MovingFamily/Family/Main.lean:74–125](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/MovingFamily/Family/Main.lean#L74-L125) and [FiniteGeneration/Main.lean:55–103](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Main.lean#L55-L103). Explaining why these estimates exist, with constants uniform in the finite levels and the primes under consideration, requires a dedicated chapter.

I have not filled that gap by appealing to an analogy with a familiar geometric purity theorem. Such an appeal would assume much of the conclusion being sought.

This is an exposition gap identified by source review. I found no basis in the inspected declarations for calling it a missing Lean proof. The earlier reported MIT checks concern the formal challenge. This chapter does not independently repeat those checks.

## 11. Where the normalized system goes next

Having produced $m,w$ and $\rho'$, define
$$
Z_v=\left\{q_v^{-w/2}\iota(\alpha):
             \alpha\text{ an eigenvalue of }\rho'(\phi_v)\right\}.
$$

Every member of $Z_v$ has absolute value one at every good place. The traces are uniformly bounded by $n$, and the irreducibility needed by the descent criterion has survived the scalar twist.

The next stage constructs a unitary cusp form $\pi$ with these normalized Satake multisets. It then forms
$$
\boxed{P=\pi\otimes|\det|^{m-w/2}.}
$$

Indeed, the Satake parameters of $P$ are
$$
q_v^{-m+w/2}Z_v
=\operatorname{Eig}\bigl(\iota\rho(\phi_v)\bigr).
$$

That is the normalization required by reciprocity. The source performs this final adjustment in [AutomorphicToGalois/Main.lean:27–44](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/Main.lean#L27-L44).

**Next chapter:** [From de Rham periods to polynomial-size descriptions of Frobenius traces](GLN-DE-RHAM-SIZE.md). Its scope should be the division-field models, the moving-family estimates, the construction of `Rep.HasCurves` and the deduction of `SizesLE`.
