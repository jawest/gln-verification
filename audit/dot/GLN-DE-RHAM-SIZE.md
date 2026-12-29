# From de Rham periods to polynomial-size descriptions of Frobenius traces

*Draft companion to §7 of the [arithmetic-normalization guide](GLN-ARITHMETIC-NORMALIZATION.md). Source revision [constantterm/gln@9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). This is a reconstruction of the source argument for human review. It does not certify the underlying estimates independently.*

## 1. The problem inside arithmetic normalization

Suppose we have a continuous representation
$$
\rho:G_{\mathbf Q}\longrightarrow\mathrm{GL}_r(\mathbf Z_\ell)
$$
unramified at all primes above some fixed numerical threshold. Assume that $\ell\nmid r$, a condition the surrounding proof arranges by adding trivial summands.

The previous chapter explained how a suitable twist puts the matrix coefficients of $\rho$ into a controlled space of de Rham periods. More precisely, for some positive integer $w$, every coefficient function $f$ has both
$$
f(g),\qquad \nu(g)^w f(g^{-1})
$$
in the positive de Rham coefficient space. Here $\nu$ is the norm character, normalized to take the value $q$ on good geometric Frobenius elements.

This is the hypothesis called [`Kummer.WeightsIn`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Kummer/Weights.lean#L90-L115).

What can such local period information tell us about the infinite collection of global numbers
$$
a_{q,j}=\operatorname{tr}\rho(\phi_q^j),
\qquad q\ \text{good},\quad j\geq1?
$$

The particular result reconstructed here produces a **single finite algebraic framework containing descriptions of all these numbers, with polynomial bounds on the complexity of those descriptions**.

The proof proceeds through two parallel constructions. It is important to keep their roles separate.

```text
Controlled de Rham coefficient functions
                |
      Uniform comparison at finite levels
                |
        Division-field models
          /                 \
         /                   \
 Moving families          Sample-lattice models
         |                   |
       Moves              Rep.HasCurves
         |                   |
 Denominator control      Digit-spread estimate
         |                   |
         |                Bounded quotients
         |                   |
         |                 SizesLE
          \                 /
           \               /
         Later integrality argument
```

This division of labor appears explicitly in [`DeRham/Main.lean:11–18`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Main.lean#L11-L18). The local theorem required by the integrality argument asks for both conclusions for the same auxiliary representation.

See [`Integrality/Main.lean:30–40`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Integrality/Main.lean#L30-L40).

## 2. What “polynomial size” actually means

The auxiliary representation is denoted $R$ below. It is constructed by `Moving.largeRep` from $\rho$, a parameter $C_0$, and the source's `UPlus` input. It retains the original matrix representation and norm character, enlarges the set of excluded primes, and supplies additional finite-level structures.

See [`MovingFamily/Family/Level.lean:28–41`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/MovingFamily/Family/Level.lean#L28-L41).

The conclusion obtained in `Generation.exists_sizesLE` is
$$
\exists O,\ \exists C\in\mathbf N,\ \forall x\in\mathbf N,\quad
R.\mathrm{SizesLE}\bigl(O,x,(x+2)^C\bigr).
$$

Expanding the definition gives
$$
\boxed{
\forall x,q,j,\quad
R.\mathrm{Good}(q),\quad j\geq1,\quad q^j\leq2^x
\quad\Longrightarrow\quad
O.\mathrm{HasSize}(a_{q,j},(x+2)^C).
}
$$

Here $R.\mathrm{Good}(q)$ means that $q$ is prime and at least the fixed threshold attached to $R$.

The quantifier order is crucial. Both $O$ and $C$ are chosen before $x,q,j$. A single description system works for all good primes and all positive powers.

Sources: [`FiniteGeneration/Main.lean:101–103`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Main.lean#L101-L103), [`Traces/Size/TraceField.lean:13–14`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Traces/Size/TraceField.lean#L13-L14), and [`Traces/Representation.lean:13–23,97`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Traces/Representation.lean#L13-L97).

### The description system $O$

The source chooses finitely many polynomial variables, a homomorphism
$$
\theta:\mathbf Z[X_1,\ldots,X_d]\longrightarrow\mathbf Z_\ell,
$$
and finitely many elements $e_1,\ldots,e_s\in\mathbf Z_\ell$.

The $e_i$ are linearly independent over the polynomial ring through $\theta$, and their polynomial span is closed under multiplication.

An element $a$ has size at most $D$ if there is a nonzero polynomial $y$ with
$$
\theta(y)\,a e_i=\sum_k\theta(P_{ik})e_k
$$
for every basis index $i$, where all of $y,P_{ik}$ satisfy
$$
\deg_{X_h} P\leq D\quad\text{for every }h,
\qquad
\sum_\alpha |P_\alpha|\leq2^D.
$$

The same denominator $y$ works for every basis vector for that particular $a$. Different traces may have different denominators.

See the definitions of [`Order` and `HasSize`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Traces/Size/Order.lean#L9-L53) and of [`Bounded`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Traces/Size/Polynomial.lean#L99-L101).

Thus “polynomial size” refers to degree and logarithmic coefficient complexity. In particular, the theorem allows polynomial variables with transcendental values in $\mathbf Z_\ell$. Proving that the relevant traces are algebraic over $\mathbf Q$, and controlling their denominators arithmetically, requires more work.

## 3. Making the de Rham condition usable at every finite level

The representation can be reduced modulo $\ell^n$ for each $n$. This produces finite Galois data. The central difficulty is to obtain estimates that remain useful as $n$ increases.

The source separates two representations at this point.

- The original representation $\rho$ determines the division fields.
- A second continuous integral representation $\tau$ supplies the coefficients to which the de Rham comparison is applied.

The distinction allows the same construction to serve both the moving-family and trace arguments.

### 3.1. The uniform comparison

Assume $\tau$ satisfies `WeightsIn w` with $w>0$. The theorem `exists_compares` selects integers $k,a>0$ and a real constant $C$.

These constants are chosen before the following data are supplied:

- A level $n$.
- An auxiliary positive modulus $M$ prime to $\ell$.
- The relevant field models, including a cyclotomic model of conductor $\ell^{n+a}M$.
- A finite additive quotient $A$ of the lattice of $\tau$, killed by $\ell^n$, with compatible Galois action.

The result compares the loss functional associated with $A$ to a cyclotomic loss functional. The cyclotomic coordinate at $\ell$ is raised to the power $w$.

The exponent shift $a$ is fixed. Passing from level $n$ to $n+a$ therefore costs a bounded number of extra $\ell$-adic digits, independently of $n$.

The actual proof first invokes `HasWeightsIn.exists_systems`. It then passes to a common field containing the relevant local configurations, expresses the two losses through local cluster data, and uses an identity supplied by the period construction to compare those configurations. The final step transfers the resulting identities to the supplied quotient using its surjectivity, annihilation by $\ell^n$, and equivariance.

Sources: [`Loss/Global.lean:12–68`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Loss/Global.lean#L12-L68) and [`Kummer/Jets/Main.lean:25–74`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Kummer/Jets/Main.lean#L25-L74).

**Exposition gap.** The passage from the positive-period realizations to the systems of local identities is a substantial mathematical input. The precise source invocation has been located. An independent ordinary-mathematical derivation of the jet-system construction and its uniform constants remains to be written. Calling this step a customary consequence of de Rham admissibility would conceal much of the argument.

### 3.2. The division-field model

Fix a ramification threshold $p_0>\ell$ for $\rho$, together with $\tau,w$ as above and a finite auxiliary indexing type.

The theorem `exists_setting` has the form
$$
\exists c,\quad\forall n,\quad
\exists\text{ a setting at level }n\text{ with constants }c.
$$

A setting includes a finite Galois extension $F_n/\mathbf Q$ through which the reduction of $\rho$ modulo $\ell^n$ factors. It satisfies
$$
p\text{ ramifies in }F_n\quad\Longrightarrow\quad p<p_0,
$$
and two root-discriminant bounds
$$
\log\operatorname{rd}(F_n)
 \leq \mathfrak d_n\log\ell+c_{\mathrm{discr}},
$$
$$
\log\operatorname{rd}(F_n)
 \leq c_{\mathrm{discr}}(n+1).
$$

The first relates the discriminant to a local different contribution. The second gives a direct linear bound in the level.

In addition, the setting supplies the source's geometric model of the places of $F_n$. For every positive real scale $d$, it provides a curve in this model with a controlled loss at $\ell$ and zero loss at unramified primes. These are formal objects in the project's theory of filtrations and registers. Their defining properties carry the mathematical content used below.

Finally, it supplies Tate control and the uniform comparison for every compatible finite quotient described above.

See [`DivisionFields/Defs.lean:16–48`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/DivisionFields/Defs.lean#L16-L48).

The construction combines the comparison theorem, the division-field discriminant estimates, a common cyclotomic ground, and the Tate estimate. The proof explicitly derives the additive group action needed by the comparison from the quotient's equivariance.

See [`DivisionFields/Main.lean:11–41`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/DivisionFields/Main.lean#L11-L41).

The essential uniformity is that the constants work across the levels. The statement permits the field and its model to vary with $n$.

## 4. The first application — moving families

One application considers an auxiliary matrix representation $\tau$ whose entries are coefficients of $\rho$ in a specific linear sense. For each entry $f$, there must exist $k\geq0$ and an integral matrix $A$ such that
$$
\ell^k f(g)=\operatorname{tr}(A\rho(g))
$$
for all $g$.

The proof repeats the representation across columns to put a matrix space into the comparison theorem. After choosing a fixed extra level $b$, the action of $\tau\bmod\ell^n$ factors through the finite Galois group supplied at level $n+b$.

There are then two commuting operations on the matrix coordinate:
$$
X\longmapsto u(g)X,
\qquad
X\longmapsto X u(g)^{-1}.
$$

The operation used for Frobenius transport at $q$ includes the weight factor,
$$
X\longmapsto q^w X u(\phi_q)^{-1}.
$$

The appearance of both the original representation and the twisted inverse is consistent with the two coefficient conditions in `WeightsIn`. The proof obtains the necessary comparison for the column representation before invoking the moving-family construction.

### The quantitative statement

For all sufficiently large choices of the auxiliary parameter $C_0$, the theorem `eventually_moves` works for all the admissible representation data above.

For each eligible $\tau$ and positive integer $m$, `HasMoving` requires
$$
\exists c>0,\quad
\forall a>1,\quad\forall\varepsilon>0,\quad
\exists C,\quad\forall\text{ sufficiently large }x,
$$
and then, for every $m$-tuple of residues
$$
\xi_i\in\mathbf Z/\ell^n\mathbf Z,\qquad
n=\lceil e^{3x}\rceil,
$$
it constructs finite-level data and a family of points $\Theta_\mu$.

Put $D=x^a$ and $\theta=x^{-c}$. For $1\leq\mu\leq e^{4x}$, the family satisfies, among other conditions,

$$
\|\Theta_\mu\|\leq C\sqrt D,
$$
$$
\operatorname{height}(\Theta_\mu)
 \leq \theta xD(d\mu),
$$
and a shear displacement bound of $\theta\sqrt D$.

For $e^{2x}\leq X\leq e^{4x}$, the averaged discrepancy between $\Theta_X$ and the Frobenius transports of $\Theta_{X/q}$, evaluated at the prescribed depths, is at most
$$
\theta x\sqrt D.
$$

The family also satisfies a fibre condition relative to integral combinations of the prescribed seed residues, allowing coefficients as large as $e^{x^a}$.

The proof checks that the logarithmic cardinality of the matrix space, the discriminant cost and the enlarged comparison level are simultaneously bounded on the scale $e^{5x}$ once $x$ is large. For example,
$$
\log\#\operatorname{Mat}_{s}(\mathbf Z/\ell^n\mathbf Z)
=ns^2\log\ell,
$$
which fits this budget because $n=\lceil e^{3x}\rceil$ and $s,\ell$ are fixed.

Sources: [`Integrality/MovingFamily.lean:26–59`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Integrality/MovingFamily.lean#L26-L59) and [`MovingFamily/Family/Main.lean:74–132`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/MovingFamily/Family/Main.lean#L74-L132).

The eventual application is to denominator control, as seen in [`Moves.commonDenominators`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Integrality/CommonDenominators.lean#L43-L60).

We now return to the other application of the division-field models.

## 5. The second application — obtaining `Rep.HasCurves`

For trace generation, the auxiliary lattice is the source's `sampleLattice` associated with $R$. It is designed so that its finite quotients encode certain readings of the representation.

The proof supplies this lattice to the division-field theorem with weight bound $w+1$. In particular, the extra positivity required by `exists_setting` is available even when the initial weight bound is zero.

### 5.1. What the curve theorem promises

For every $\varepsilon>0$, `Rep.HasCurves` provides
$$
\delta>0,\qquad\theta>0,\qquad P\in\mathbf R
$$
such that for every sufficiently large $n$ there is a model $M_n$ and a choice of lifts $\phi$ satisfying
$$
R.\mathrm{Curved}
  (n,M_n,\phi,\varepsilon n,\delta n,\theta,P).
$$

This contains four requirements.

1. **Frobenius compatibility.** At good primes, each chosen lift is conjugate to the designated Frobenius element.

2. **Equidistribution.** For each positive window width $u$ and each element of the finite auxiliary group `Copy`, the appropriate weighted prime-window mass tends to $u/|\mathrm{Copy}|$.

3. **A Bézout inequality.** For two uniform readings with squared drifts at most $\delta n$, the noise of the first and the information point of the second satisfy the model's Bézout bound with error $\varepsilon n$.

4. **A cancellation inequality.** For every good $q$, every $j\geq1$, and every pair of marks that become sufficiently close to opposite after Frobenius transport, the corresponding cancellation bound holds with error $\varepsilon n$.

The last two requirements use the project's geometry of information, noise, filtrations and marks. The precise inequalities matter. For example, the Bézout statement starts with local inner-product lower bounds for primes in the range $\mu/2\leq p\leq2\mu$ and yields an eventual lower bound for a different prime-window pairing. Cancellation gives an eventual upper bound for the sum of a squared norm and a related pairing.

Sources: [`FiniteGeneration/TraceField.lean:16–28`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/TraceField.lean#L16-L28) and [`FiniteGeneration/Defs.lean:12–23`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Defs.lean#L12-L23).

One subtlety is worth emphasizing. The constants $\delta,\theta,P$ precede the choice of level. The asymptotic prime-window assertions inside a particular model are separate limits. The definition does not supply a single effective starting point for all those limits across all levels.

### 5.2. A key estimate — why the errors are linear in $n$

The following is an instructive part of the actual proof of `Generation.hasCurves`.

The model associates a norm to a mark of the finite sample space. For a mark $z$,
$$
\|z\|^2
\leq\|\mathrm{whole}\|^2
\leq (\dim R)n\log\ell.
$$

The first inequality comes from a cardinality calculation. In the decomposition defining a mark, its squared norm is the logarithm of the cardinality of a factor, which is bounded by the logarithm of the cardinality of the whole sample space.

Choose $B>0$, independent of $n$, with
$$
(\dim R)\log\ell\leq B^2.
$$
Every relevant mark therefore has norm at most
$$
T=B\sqrt n.
$$

The small-cost theorem supplies a constant $C$ such that for each fixed tolerance $\eta>0$, at every sufficiently large level, a reading with sufficiently small drift admits a nearby mark with cost at most $Cn$ and displacement at most $\eta\sqrt n$. Its hypotheses include the Tate and comparison controls established above, bounded seed generation and the height condition for the reading.

See [`ReadingsOfSmallCost.lean:34–48`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/ReadingsOfSmallCost.lean#L34-L48).

The Bézout and cancellation theorems are formulated at a general norm scale $T$. Supply them with target tolerance
$$
\frac{\varepsilon}{B^2}.
$$
Let $\eta_1>0$ and $\eta_2>0$ be the respective tolerances returned by those theorems. Set
$$
\delta=
\min\left\{\frac{\eta_1 B}{2},\,\eta_2 B\right\}^{2}.
$$

If the squared drift is at most $\delta n$, then
$$
\operatorname{drift}
\leq\frac{\eta_1B}{2}\sqrt n
=\frac{\eta_1 T}{2}.
$$

This leaves the margin needed to apply the approximation by low-cost marks. The corresponding condition on the squared norm of a transported opposite pair similarly gives a bound of $\eta_2 T$.

The cost and error scales are now exactly the ones needed:
$$
Cn=\frac C{B^2}T^2,
\qquad
\frac{\varepsilon}{B^2}T^2=\varepsilon n.
$$

This calculation explains why the final curve condition has linear error in the level. It also exhibits all the choices that must remain independent of $n$. A bound allowing $B$ or the approximation tolerances to deteriorate arbitrarily with $n$ would fail to establish the stated `HasCurves` quantifiers.

The source then constructs the finite Galois action on the sample, applies the comparison to the surjective sample quotient, and invokes the field-to-model theorem. Frobenius compatibility and equidistribution come from the finite field model. The two geometric estimates supply the remaining clauses.

Sources: [`FiniteGeneration/Main.lean:15–22,55–99`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Main.lean#L15-L99) and [`FiniteGeneration/GaloisPlaces.lean:47–87`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/GaloisPlaces.lean#L47-L87).

## 6. From curves to an obstruction on digits

The next step converts the geometric inequalities into an arithmetic restriction on multiplication by a Frobenius trace.

Work in
$$
A_n=\mathbf Z/\ell^n\mathbf Z
$$
with $n=2k$. Choose a digit set $S\subset A_n$ containing zero and having exactly one representative for each residue modulo $\ell^k$.

Write
$$
\Delta=S-S,\qquad L=k\log\ell.
$$

The proof allows quite general choices of representatives, chosen later to fit the algebraic description system.

Two measurements are relevant. For a set $K\subset A_n$, define
$$
\operatorname{carry}_S(K)
=
\log\#\left(
  \ell^k A_n\cap(\Delta+\Delta+K)
\right).
$$

For $a\in A_n$, define
$$
\operatorname{spread}_S(a)
=
L-\log\#\{z\in\Delta:az\in\Delta\}.
$$

The carry bounds count how many distinct high-digit corrections can occur. The spread measures how few differences of the digit set remain differences after multiplication by $a$.

See [`Traces/Digits.lean:10–36`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Traces/Digits.lean#L10-L36).

### The spread theorem

From `R.HasCurves`, the source obtains integers $N,Q,k_0$, with $N>0$, such that the following holds uniformly.

For every eligible digit set at $n=2k$ with $k\geq k_0$, assume
$$
\operatorname{carry}_S(\Delta)\leq L/N.
$$

Take any good prime $q$ and $j\geq1$ with $q^j\geq Q$. Assume also that for every good prime $p$ satisfying
$$
p^2\leq Qq^j,
$$
one has
$$
\operatorname{carry}_S(\overline{a}_{p,1}\Delta)
\leq L/N,
$$
where the bar denotes reduction modulo $\ell^n$.

Then
$$
\boxed{
\operatorname{spread}_S(\overline{a}_{q,j})
 \leq (1-1/N)L.
}
$$

Equivalently,
$$
\#\{z\in\Delta:\overline{a}_{q,j}z\in\Delta\}
\geq e^{L/N}=\ell^{k/N}.
$$

Thus, provided multiplication by the earlier prime traces produces few carries, multiplication by the new prime-power trace must preserve a substantial collection of digit differences.

The conclusion applies directly to prime powers. The hypothesis only asks for first-power traces at primes up to $\sqrt{Qq^j}$.

See [`HasCurves.exists_spread_le`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/TraceField.lean#L85-L124).

### Why the geometric inequalities force this conclusion

The proof constructs special uniform readings from $S$.

A small carry bound controls the drift of these readings and gives the local inner-product estimates needed for Bézout. Excessive spread for the new trace would make a transported noise point and an information point sufficiently close to opposite for the cancellation inequality to apply.

The proof arranges the mass and norm identities of the readings so that these inequalities would force
$$
t\leq12000\,|\mathrm{Copy}|^2 e,
$$
where
$$
t=|\mathrm{Index}|\,k\log\ell,
\qquad e=\varepsilon n.
$$

Since $n=2k$, the left-hand side is exactly
$$
t=\frac{|\mathrm{Index}|\log\ell}{2}\,n.
$$

The source chooses $\varepsilon>0$ before taking large levels so that
$$
12000\,|\mathrm{Copy}|^2\varepsilon
<
\frac{|\mathrm{Index}|\log\ell}{2}.
$$

The displayed inequality is then impossible. This is where the ability to demand arbitrarily small linear errors from `HasCurves` becomes essential.

See [`Curved.le_of_spread` and the choice of constants](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/TraceField.lean#L32-L112).

## 7. From digit differences to bounded algebraic quotients

The most useful consequence is a one-step propagation theorem.

$$
\boxed{
\begin{gathered}
\exists Q\in\mathbf N,\quad
\forall O,\quad\exists c\in\mathbf N_{>0},\\
\forall D_0>0,\ q\text{ good},\ j\geq1,\ q^j\geq Q,\\
\left[
\forall p\text{ good with } p^2\leq Qq^j,\quad
O.\mathrm{HasSize}(a_{p,1},D_0)
\right]\\
\Longrightarrow
O.\mathrm{HasSize}(a_{q,j},cD_0).
\end{gathered}
}
$$

Notice that $Q$ can be chosen before the description system $O$. The multiplicative cost $c$ can depend on $O$, but is independent of $D_0,q,j$.

This is [`HasCurves.exists_hasSize`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/TraceField.lean#L126-L166).

Here is the mathematical mechanism.

Choose a finite collection of monomials in the polynomial variables of $O$, multiplied by the basis elements of $O$. Bound their degrees by a constant times $D_0$ and the sizes of their integral coefficients by an exponential in $D_0$. Let $B$ be the resulting bounded span.

The proof seeks a nonzero $y\in B$ with
$$
a_{q,j}y\in B.
$$

Such a pair immediately presents $a_{q,j}$ as a quotient of two bounded expressions. An algebraic quotient estimate then converts this into the required `HasSize` conclusion.

Suppose no such $y$ exists. The source's digit-construction theorem uses the linear independence of the monomials to construct digit systems in which the target multiplier $a_{q,j}$ has large spread. Meanwhile, the bounded descriptions of the smaller prime traces imply small carries for those multipliers.

This contradicts the spread theorem.

There are three substantive ingredients in this transition.

- `Order.exists_nearlyKeeps` connects a bounded description to control of carries.
- `Digits.eventually_exists_le_spread` constructs the digit systems under the hypothesis that no bounded quotient exists.
- `Order.exists_hasSize_quotient` turns the recovered pair $y,a_{q,j}y$ into a controlled multiplication matrix.

The precise assembly, including its choices of degree and coefficient budgets, is visible in [`TraceField.lean:129–166`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/TraceField.lean#L129-L166).

This argument also explains the role of allowing general digit representatives. They can be tailored to the bounded monomial spans associated with $O$.

## 8. Why the complexity grows polynomially

The final induction is particularly transparent once the preceding propagation theorem has been obtained.

Choose $Q$ from that theorem. Since there are only finitely many relevant traces in the initial range, choose one description system $O$ and a bound $D$ for them. With $O$ fixed, obtain the corresponding propagation factor $c>0$.

The induction proves
$$
\boxed{
q^j\leq2^{Q+2^i}
\quad\Longrightarrow\quad
O.\mathrm{HasSize}(a_{q,j},c^i(D+1))
}
$$
for every $i\geq0$, every good $q$ and every $j\geq1$.

The initial range $i=0$ was included in the finite choice of $O,D$.

Suppose the assertion holds at $i$, and consider
$$
q^j\leq2^{Q+2^{i+1}}.
$$

If $q^j<Q$, the previous bound suffices. Otherwise apply the one-step propagation theorem.

Every required prime $p$ satisfies
$$
p^2\leq Qq^j
\leq 2^Q\,2^{Q+2^{i+1}}
=2^{2(Q+2^i)}.
$$
Consequently
$$
p\leq2^{Q+2^i}.
$$

All the necessary prime traces are therefore within the previous induction range. Their size bound is $c^i(D+1)$, so the new trace has size at most
$$
c^{i+1}(D+1).
$$

This completes the induction.

For an arbitrary $x$, take $i=\lfloor\log_2 x\rfloor+1$, with the natural-number convention at zero. The required number of propagation steps grows logarithmically with $x$. Since each step multiplies the description bound by a fixed constant, there is an integer $C$ with
$$
c^i(D+1)\leq(x+2)^C.
$$

The source implements exactly this induction in [`HasCurves.exists_sizesLE`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/TraceField.lean#L168-L193).

The square-root cutoff in the propagation theorem is decisive. It permits a doubling of the logarithmic range with each fixed multiplicative increase in cost.

This also identifies the precise `exists_sizesLE` proof used here. There is another theorem with a similar name in the bounded-conductor development. The de Rham argument invokes the `HasCurves` version reconstructed above.

## 9. A control example — a finite character times a norm power

Take a finite-order character $\chi$ with values in $\mathbf Z_\ell^\times$, unramified outside finitely many primes, and consider
$$
\rho=\chi\nu^b,\qquad b\geq0.
$$

At good primes,
$$
a_{q,j}=\chi(\phi_q)^j q^{bj}.
$$

For a particularly elementary case take $\chi$ quadratic. Then
$$
a_{q,j}=\pm q^{bj}.
$$

Use a description system with no polynomial variables and basis $1$. Choose denominator $1$. If $q^j\leq2^x$, then
$$
|a_{q,j}|\leq2^{bx}.
$$

Thus the coefficient length is bounded by $2^{bx}$, and the required size is at most $\max(1,bx)$. An exponent $C$ can plainly be chosen so that
$$
\max(1,bx)\leq(x+2)^C
$$
for every $x$.

This control checks the intended normalization and the meaning of the complexity estimate. The actual absolute size of a trace can grow exponentially in $x$, while its description size grows only linearly.

It also illustrates why the power $j$ must appear through the product $j\log q$. The uniform conclusion includes arbitrarily high powers of any fixed good prime.

[Companion: why nearly opposite Frobenius marks cancel](GLN-FROBENIUS-CANCELLATION.md), including the uniform estimate passed to the trace-size argument.

## 10. What remains to be explained independently

The source provides a concrete chain of lemmas from the controlled period condition to a polynomial trace-size estimate. The reconstruction above follows the quantifier order, the scaling argument in `Generation.hasCurves`, the spread contradiction, the bounded-quotient transition and the final induction.

Several deeper inputs deserve their own mathematical treatment.

| Input | Role in this chapter | Status of the reconstruction |
|---|---|---|
| Finite Galois restriction, Frobenius conjugacy and elementary cardinality bounds | Transfer between representations and finite samples | Standard mathematical mechanisms |
| `UPlus` | Supplies the ambient finite-level structure used by `largeRep` | Explicit independent input to this construction |
| `HasWeightsIn.exists_systems` | Extracts uniform local identities from period realizations | Located at the actual comparison proof |
| Cyclotomic ground and Tate control | Supplies common geometric and cost data across finite levels | Located at `exists_setting` |
| Low-cost approximation, Bézout and cancellation | Converts arithmetic comparison into `HasCurves` | Interfaces and scale conversion reconstructed |
| Digit construction and bounded-quotient lemma | Converts a forbidden spread pattern into finite algebraic descriptions | Contradiction mechanism reconstructed |
| Square-root propagation | Extends a finite initial description to every good prime power | Full elementary induction reconstructed |

In particular, the two main geometric estimates are stated in [`FiniteGeneration/Bezout/Main.lean:82–155`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Bezout/Main.lean#L82-L155) and [`FiniteGeneration/Cancellation/Main.lean:107–179`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Cancellation/Main.lean#L107-L179). Their ordinary-mathematical proofs remain the principal geometric exposition gap in this chapter.

The chapter ends with a common finite description system and polynomial complexity control for the Frobenius traces. The next arithmetic step is to explain how the moving-family estimates and the remaining algebraic arguments eliminate unwanted transcendence and control denominators. That is the appropriate continuation within the arithmetic-normalization guide.

---

**Audit note.** All upstream source links above use `9924a353b78b2920c20fdf585ae0e302d6206451`. This chapter is based on source review and adds no kernel replay.
