# Reciprocity for $\mathrm{GL}_n$ over number fields

**A technical reader’s guide · Integrated review draft**

This manuscript follows the Lean development in *constantterm/gln* at revision **9924a353b78b2920c20fdf585ae0e302d6206451**. Each source link selects lines in that revision. Theorems A–D below state what the development asserts in its conventions. We reconstruct the deductions between major inputs, identify where those inputs enter and give elementary checks of the normalization and local comparison.

**Scope of checking.** The [independent checks reported for the challenge](https://math.mit.edu/~drew/gln/) concern the comparison of formal statements and the checking of a submitted proof export. This guide relies on that report as background only. No checker was rerun for this edition. Acceptance of a formal export does not by itself establish that the definitions express every intended textbook convention, validate the prose below, or supply independent mathematical proofs of the imported results. We use the modular proof files for the argument and the challenge file for selected declarations.

## 1. The correspondence

Fix a number field $F$, a prime $\ell$, a positive rank $n$ and a field isomorphism $\iota:\overline{\mathbf Q}_\ell\to\mathbf C$. Write $G_F=\operatorname{Gal}(\overline F/F)$. The cuspidal theorem first uses a model of $F$ inside the source’s fixed algebraic closure of $\mathbf Q$, together with an $F$-isomorphism to the chosen algebraic closure of $F$. The model theorem transports the result to arbitrary number fields. At that level we fix local correspondence data $(a,\epsilon,\mathrm{rec})$ satisfying the source’s local Langlands predicate.

A representation $\rho:G_F\to\mathrm{GL}_n(\overline{\mathbf Q}_\ell)$ is **geometric** here if it is continuous, ramified at finitely many finite primes and de Rham in the specified sense. A cusp form $P$ is **$L$-algebraic** if every entry of its infinitesimal character at every embedding $F\hookrightarrow\mathbf C$ is an integer.

At a finite place $v$, write $q_v=Nv$. An arithmetic Frobenius lift $g_v$ acts on residues by $x\mapsto x^{q_v}$. The matching equation is

$$
\boxed{\operatorname{Roots}\bigl(\iota\det(XI-\rho(g_v^{-1}))\bigr)
=\operatorname{Sat}(P_v).}\tag{1}
$$

The embedding acts on polynomial coefficients. Equality is of multisets, with multiplicities. Outside a finite set of $v$, one Hecke multiset at $v$ must work for every prime of $\overline F$ above $v$ and every such lift. The inverse in (1) fixes the sign of both twists below.

**Theorem A · Galois to automorphic.** Every irreducible geometric $\rho$ admits an $L$-algebraic cuspidal $P$ satisfying (1).

**Theorem B · Automorphic to Galois.** Every $L$-algebraic cuspidal $P$ admits an irreducible geometric $\rho$ satisfying (1).

**Theorem C · Uniqueness and normalization.** The matching cusp form is unique. Given an irreducible geometric $\rho$ matching $P$, any continuous representation of the same rank matches $P$ exactly when it is conjugate to $\rho$. There are $m,w\in\mathbf N$, a normalized representation $\rho'$ and a unitary cusp form $\pi$ such that, after transport of the Galois group,

$$
\rho'=\chi_\ell^{-m}\otimes\rho,\qquad
P=\pi\otimes|\det|^{m-w/2}.
$$

Here $\chi_\ell$ is the cyclotomic character. The everywhere-tempered assertion is for **$\pi$**. In the source’s parameter coordinates the second entries vanish at finite and real places, and their real parts vanish at complex places. The twist giving $P$ can be nonunitary. The normalized pair satisfies the specified finite-place comparisons and the archimedean and weight conditions.

**Theorem D · Isobaric reciprocity.** Semisimple geometric representations correspond, up to conjugacy, to $L$-algebraic isobaric data. Rank is preserved, and irreducibility corresponds to a single cuspidal constituent. In the transported parameter-family formulation uniqueness is up to the specified isomorphism. Section 8 distinguishes the local conclusions for general, semisimple and pure matching pairs.

[Cuspidal definitions and theorem](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/Statement.lean#L13-L53) · [Tempered parameters](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2615-L2618) · [Isobaric statement](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22460-L22477) · [Geometric and eigenvalue conditions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23677-L23685) · [Model transport](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23711-L23730)

## 2. How to read the two proofs

| Stage | From $\rho$ | From $P$ |
|---|---|---|
| Choose a normalization | Find an integral pure cyclotomic twist | Write $P$ as a real absolute-value twist of a unitary form |
| Obtain arithmetic data | Bound the complexity of Frobenius traces on an auxiliary lattice | Realize the algebraic system by a weighted cover |
| Construct the other object | Induce to $\mathbf Q$ and descend a cuspidal constituent | Construct a continuous adic companion and dualize it |
| Establish the required type | Separate individual places by auxiliary extensions | Establish irreducibility by descent and apply the arithmetic-to-de-Rham theorem |
| Return to (1) | Twist $\pi$ by $m-w/2$ | Twist $\rho_1$ by $\chi_\ell^m$ |

The common transfer proof supplies two different inputs. Exact induction and the form transfers furnish descent laws. The adelic transfer comparison supplies the cover-based existence result. The reverse proof uses automorphy of **pure polynomial data** to prove irreducibility before it invokes the de Rham theorem. This order explains why it can use descent at that stage.

~~~text
Auxiliary counting + patched occurrence + arithmetic cohomology
                 ↓
Simultaneous weak transfers → induction to Q → every-field transfers
                  ↙                                      ↘
       induction and descent                         adelic comparison
                 ↓                                           ↓
geometric ρ → arithmetic trace                      cusp P → cover
                 ↓                                           ↓
      rational automorphy                           adic companion
                 ↓                                           ↓
        cuspidal descent ── pure-data automorphy ──→ irreducibility
                 ↓                                           ↓
         automorphic twist                         de Rham + Galois twist
                  ↘                                      ↙
                    matching, uniqueness and direct sums
                                    ↓
                     general local comparison by cases
~~~

[The two calls in the assembly](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/Main.lean#L27-L78) · [Explicit hypotheses](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/Hypotheses.lean#L9-L27)

## 3. The shared transfer argument

### 3.1. What patching must produce

Fix a ground-field model $K_0$ and a finite set $Z$ of rational primes. For all sufficiently large primes $p$, the proportion theorem supplies a CM field $k$, an abelian extension $k'/\mathbf Q$ and tower data involving $K_0k'$ and $L$. Every prime $l\in Z$ is unramified in $k'$ and each residue degree over $l$ divides $\operatorname{ord}_p(l)$.

For every lower bound $N_0$, one can choose a prime rank $N\ge N_0$. For every prescribed weight gap there is then a tower of this rank meeting that gap, with constants $\delta>0$ and $x_0$. For every real $x\ge x_0$ some integer $e\in[x,2x]$ supplies at least

$$
\delta T(e)^{N(N+1)/4},\qquad T(e)=\prod_{v\in S_d}q_v^e
\tag{2}
$$

distinct eligible systems of unramified parameters. Each counted system admits weak base change to the designated composite and to every intermediate field satisfying the specified layer condition. The witnesses realizing the transfers may vary. The original system is fixed while the field varies.

The source obtains the counted family first. In the proof of *proportion*, the representation attached to one datum is already fixed when *matched (mid (I p))* is invoked with a variable field. Separate lower bounds for each field would give no such intersection estimate.

[Field quantifiers](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/Statement.lean#L5-L11) · [Counting predicate](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/Towers/PrimeRankDefs.lean#L14-L35) · [Depth and weak change](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/Towers/Defs.lean#L61-L89) · [Simultaneous application](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/Proportion.lean#L34-L44)

### 3.2. From patched occurrence to forms

At sufficiently deep level, with weight and inertial characters as prescribed, *aut_of_mem* takes a lift unramified off the specified $p$-places and a support membership proof to an automorphic realization. The construction of the closed supports, the local approximation and the tower arithmetic are inputs here.

One algebraic step can be seen directly. For a complex with Hecke action and character $\theta$, absence requires in each degree some operator acting by zero on homology but with $\theta(T)\ne0$. A nonzero eigenclass $h$ in that degree would give $0=Th=\theta(T)h$. This contradicts absence in the one degree that matters. A comparison of complexes and parabolic cohomology is needed to turn failure of isobaric realization into the required absence.

The analytic step uses boundary removal twice. A Hecke operator $\tau$ with $\theta(\tau)\ne0$ first gives a representative $\beta$ compactly supported modulo the lattice. An eigenrelation gives $T\beta-\theta(T)\beta=du_T$. Compact support of the derivative leaves open the behavior of $u_T$ at infinity. Applying boundary removal to $u_T$ gives compact $b_T=\tau u_T-d\eta_T$. Hence for $c=\tau\beta$,

$$
Tc-\theta(T)c=db_T.
$$

The class survives since $\theta(\tau)\ne0$. The compact primitives allow the harmonic projection argument to preserve the eigenrelations. Finite-dimensional interior cohomology, regularity, the reproducing kernel and the classification of the noncuspidal contribution are analytic inputs. Cuspidality in this argument needs the further exclusion of decomposable systems.

[Occurrence](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/EveryField/Automorphy/Assembly/PatchedOccurrence.lean#L13-L47) · [Two applications on forms](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/AutomorphicForms/Eigensystems/FixedVectors.lean#L321-L368) · [Automorphic realization](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/AutomorphicPoints.lean#L22-L30) · [Support construction](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/Supports.lean#L10-L19) · [Tower input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Main.lean#L10-L19)

### 3.3. Eliminating auxiliary characters

**Weak induction lemma.** For every model $K$ and cusp form $f$ over $K$ with almost-everywhere Satake data and the required tower base changes, *Vary.main* produces a unitary real isobaric sum over $\mathbf Q$ of rank $[K:\mathbf Q]\operatorname{rank} f$. At almost every $p$ its parameters are the multiset union over $v\mid p$ of all $f(v/p)$-th roots of the entries at $v$. Here $f(v/p)$ denotes residue degree. The hypothesis called *Sph* requires Satake data almost everywhere.

The proof uses (2), the analytic tower implication *A01′*, the unramified parameter comparison and the ambient transfer laws. The deduction of *A01′* from analytic estimates on forms and conductors is a major separate input.

Let $t$ be the trace of the desired induced parameter family and $S$ its finite set of ramified places. For each finite set $P$ of rational places, include its underlying primes and the prime divisors of the discriminant of $K$ in $Z$. The extra primes allow a disjointness argument for the auxiliary abelian field. Induction over the composite, followed by character decomposition, gives for every sufficiently large auxiliary prime $p$ multisets $A,X$ of automorphic traces and distinct auxiliary characters respectively, with $1\in X$. In the algebra of almost-everywhere data $D$ one has

$$
D(\textstyle\sum A)=D(t\textstyle\sum X).
$$

At each $v\notin S$ the local trace identity holds for every Weil element $w$,

$$
\sum_{a\in A}a_v(w)=t_v(w)\sum_{\chi\in X}\chi_v(w).
$$

All characters in $X$ are unramified on $P$. For $v\in P$ above $l$, they take value one whenever $\operatorname{ord}_p(l)$ divides $\deg w$.

**Why one multiset suffices.** For two choices of auxiliary solution, multiply the two identities in $D$ by the opposite character sums. Independence of cuspidal multisets in $D$ identifies the multisets of products $A X'$ and $A' X$. This independence is an imported theorem. Choose the second prescribed set large enough to contain the exceptional places of the first solution. Filtering by unramifiedness then removes unwanted twists. A character unramified everywhere is trivial in the auxiliary family and occurs only once. The proof also uses the real-part bound on inertia traces to rule out cancellation of ramification among constituents at newly prescribed places. Comparing two choices with a common third enlargement produces a fixed multiset $U$ of cuspidal traces. Whenever all auxiliary characters at $v$ take value one on $w$, cancellation of $\#X>0$ yields $\sum_{u\in U}u_v(w)=t_v(w)$.

**Why these elements suffice.** Fix $v\notin S$ above $l$ and $w$. The difference
$$
h(n)=\sum_{u\in U}u_v(w^n)-t_v(w^n)=\sum_i c_i\alpha_i^n
$$
is a finite exponential sum. For each sufficiently large prime $s$, choose a prime divisor $p$ of $1+l+\cdots+l^{s-1}$. Then $\operatorname{ord}_p(l)\mid s$. If the order is one, $p=s$ by reduction of the sum modulo $p$. Otherwise the order is $s$, giving $p\ge s$. We can thus use the preceding construction with $P=S\cup\{v\}$, and obtain $h(sn)=0$ for all $n\ge0$.

After combining equal bases, choose $s$ large enough that the $\alpha_i^s$ remain distinct. A collision between distinct nonzero bases would require a fixed nontrivial root-of-unity order to divide $s$. The Vandermonde system for the first as many indices as there are bases forces every $c_i=0$. The source uses linear independence of multiplicative characters. In particular $h(1)=0$. Reassembling $U$ gives weak induction.

[Weak parameter definitions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/AutomorphicForms/Defs.lean#L19-L56) · [Analytic input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/ArtinTheorems.lean#L19-L34) · [Auxiliary field](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/VaryingPrime.lean#L38-L51) · [Local solutions and final application](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/VaryingPrime.lean#L77-L133) · [Exponential sums](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/ExponentialSums.lean#L9-L42) · [Fixed multiset lemma](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/ExponentialSums.lean#L46-L103)

### 3.4. From weak to exact transfer

The soluble tower argument *cyc* provides the tower hypothesis needed by weak induction. For every inclusion of field models $F\subseteq K$, *weak* obtains weak induction from $K$ to $F$ and weak base change in the other direction for forms with Satake data almost everywhere. The proof uses induction to $\mathbf Q$, weak base change from $\mathbf Q$, a Galois overfield and the comparison called *e52*. Base change preserves the rank and raises each good Satake parameter to the relative residue degree.

The missing information is at exceptional and infinite places. The proofs *exI* and *exB* keep the weakly transferred sum and compare its parameter family with the desired induction or restriction. Functional equations give gamma-factor comparisons. Determinants, comparisons against monomial factors and a parameter-identification theorem enter the exactness criterion. The restriction argument uses the already established exact induction to obtain twisted functional equations. These analytic identification results are inputs. The outcome includes the finite Weil–Deligne induction and restriction relations and the real and complex parameter transformations.

After field-isomorphism transport, *EF.Head* supplies the every-field assertions for each choice of local Langlands data. Two uses of this theorem must be distinguished. The transfer specialization gives exact induction, base change and tensor transfer with a tempered factor for descent. A second specialization gives the adelic comparison used by the cover construction in Section 6.

[Assembly](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/Main.lean#L6-L8) · [Weak transfer and transport](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/InductionToRationals.lean#L29-L73) · [Exact induction](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/ExactTransfer.lean#L10-L80) · [Restriction and base change](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/ExactTransfer.lean#L82-L191) · [Exact local conditions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/AutomorphicForms/Defs.lean#L59-L88) · [Every-field output](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Statement.lean#L4-L6) · [Descent input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Transfers/EveryFieldConditional.lean#L4-L6) · [Exact transfers](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Transfers/Exact.lean#L1-L4) · [Adelic transfers](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Transfers/Main.lean#L1-L4)

## 4. Arithmetic normalization of a geometric representation

**Intermediate theorem.** Given the input of Theorem A, there are a number field $E$, an embedding $j:E\hookrightarrow\overline{\mathbf Q}_\ell$, $m,w\in\mathbf N$, a finite exceptional set and $P_v\in E[X]$ such that at every good $v$ and every permitted lift,

$$
\det(XI-q_v^m\rho(g_v^{-1}))=j(P_v),\qquad
P_v\in\mathcal O_E[X],\qquad
|\alpha|=q_v^{w/2}.\tag{3}
$$

The last equation holds for every root of every complex realization of $P_v$. Consequently the inverse-Frobenius weight of the original representation is $w-2m$.

### 4.1. Moving to an integral lattice

The de Rham coefficient theorem supplies an auxiliary integral representation $M$ of $G_{\mathbf Q}$ and coefficients satisfying
$$
\operatorname{tr}\rho(g)=\sum_{a,b}c_{ab}M(g)_{ab}\quad(g\in G_F).
$$
This is membership in a span of matrix coefficients. It permits the auxiliary representation to have a different dimension. Padding by $k>0$ trivial summands makes the rank prime to $\ell$. The moving-family theorem and the geometric estimate below apply to the same padded object. The former supplies denominator control, the latter a bound on descriptions of traces.

[Lattice reduction](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Kummer/ReductionToIntegrality.lean#L80-L85) · [Coefficient condition](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Purity/Defs.lean#L16-L28) · [Combination](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Main.lean#L11-L21)

### 4.2. Two estimates on the same finite model

Division fields at level $n$ supply finite permutation actions on samples. The model associates filtered points, called marks, to information and noise of uniform readings of the sample. The following scale calculation is independent of the construction of the underlying curves.

**Bézout.** For every target $\varepsilon>0$ there is an approximation tolerance $\varepsilon'>0$ such that for every $C\ge0$ there are $0<\theta\le1$ and a threshold $P$ uniform over admissible fields, actions and marks. The hypotheses include curve and loss data, a conductor bound and ramification control. Two marks of norms at most $T>0$ must admit the specified approximations with distance at most $\varepsilon'T$ and cost coefficient $CT^2$. For every $b>0$ and $\mu\ge P$, lower bounds $-\varepsilon T^2$ on the relevant pairings at all primes $\mu/2\le p\le2\mu$ give an eventual lower bound of the same size for the transformed pairing in a window at $X/\mu$, at depth scale $\theta bX$.

**Cancellation.** For every target $\varepsilon>0$ one tolerance $\eta>0$ works for every admissible action, unramified prime $q$, place with element $g$, $j\ge1$ and pair of marks of norm at most $T$. Disjoint sheets over $q$ and
$\|(g^j)_*x\mathbin{\dot+}x'\|\le\eta T$
give an eventual upper bound $\varepsilon T^2$ on a squared norm plus the related pairing at $\mu=q^j$, with depth scale $bX$ for each $b>0$.

Choose $B>0$ with $\dim(R)\log\ell\le B^2$. Use $T=B\sqrt n$, target $\varepsilon/B^2$ and cost coefficient $C/B^2$. Thus the actual error is $\varepsilon n$ and the cost coefficient is $Cn$. For the returned tolerances $\varepsilon_1,\varepsilon_2$, the common squared-drift bound is $\delta n$ where $\delta=\min(\varepsilon_1B/2,\varepsilon_2B)^2$. The order of choice in *HasCurves* is

$$
\forall\varepsilon>0\ \exists\delta,\theta>0,\ P\
\forall n\gg1\ \exists M_n,\phi_n.
$$

The field, marks and model can vary with $n$. Eventual bounds as $X\to\infty$ inside the model do not specify a uniform starting value across all levels.

[Window pairings](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Defs.lean#L12-L23) · [Bézout quantifiers](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Bezout/Main.lean#L82-L92) · [Cancellation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Cancellation/Main.lean#L107-L113) · [Scale calculation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/Main.lean#L55-L103) · [Curved models](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/TraceField.lean#L16-L28)

**Geometric inputs.** The cancellation argument uses a Riemann–Roch comparison. With disjoint supports and $\sum_i a_i\deg D_i\le d$, the limiting normalized dimension of constrained sections multiplied by $d$ equals the slope excess above $\deg L-d$. The ultrafilter argument gives ordinary convergence of the corresponding finite-model quantities. One error is controlled, for each fixed divisor $D$ and each $\varepsilon>0$, by an eventual bound $\varepsilon\deg(\psi)/d$ along the thin-divisor filter. The underlying reduction congruence requires the frequency correction $F(u)+f(y)/\operatorname{freq}(u)\le D(yu)$ on positive supports. The weak-curve reduction law and the construction of the models remain inputs here.

[Dimension](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Dimension.lean#L272-L277) · [Limit](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Sections/RiemannRoch/Limit.lean#L44-L63) · [Fixed divisor](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/Vanishing.lean#L148-L150) · [Reduction](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Cover/FarFibre/FermatCongruence.lean#L77-L81)

### 4.3. How a digit constraint bounds a trace

Write $a_{q,j}$ for the auxiliary Frobenius power traces. Let $A=\mathbf Z/\ell^{2k}\mathbf Z$, choose representatives $S$ modulo $\ell^k$ containing zero, and set $\Delta=S-S$, $H=k\log\ell$. Put

$$
\begin{aligned}
\operatorname{carry}(K)&=\log\#(\ell^k A\cap(\Delta+\Delta+K)),\\
\operatorname{spread}(a)&=H-\log\#\{z\in\Delta:az\in\Delta\}.
\end{aligned}
$$

The two geometric estimates, together with the reading construction, yield fixed natural numbers $N>0,Q,k_0$. For every $k\ge k_0$, every such $S$, good $q$ and $j\ge1$ with $q^j\ge Q$, assume $\operatorname{carry}(\Delta)\le H/N$ and $\operatorname{carry}(a_{p,1}\Delta)\le H/N$ at every good $p$ with $p^2\le Qq^j$. Then

$$
\operatorname{spread}(a_{q,j})\le(1-1/N)H.
$$

Traces here are reduced modulo $\ell^{2k}$. Thus multiplication by a new trace must preserve many differences whenever multiplication by earlier first traces has small carries.

An order $O$ in the size argument has polynomial parameters $\theta:\mathbf Z[X_1,\ldots,X_d]\to\mathbf Z_\ell$ and a finite nonempty independent family $e_i$ closed under multiplication in polynomial coordinates. Size at most $D$ means that a common nonzero polynomial $y$ gives
$$
\theta(y)a e_i=\sum_j\theta(P_{ij})e_j
$$
with each variable degree at most $D$ and sum of absolute coefficients at most $2^D$ in $y$ and every $P_{ij}$. The denominator can vary with $a$.

If no bounded nonzero $y'$ and bounded $ay'$ exist in the prescribed monomial span, the independent digit construction produces representatives with excessive spread. The size bounds on earlier traces control their carries. The contradiction gives a quotient, which the order lemma converts to the required multiplication coordinates. The resulting implication has the order $\exists Q\,\forall O\,\exists c>0\,\forall D_0>0,q,j$. Under the same goodness and size-of-prime conditions, size $\le D_0$ for all the earlier first traces implies size $\le cD_0$ for $a_{q,j}$.

Choose a single order containing the finite initial set at bound $D$. Inductively,
$$
q^j\le2^{Q+2^i}\quad\Longrightarrow\quad
\operatorname{size}_O(a_{q,j})\le c^i(D+1).
$$
Indeed, at step $i+1$, the primes required by the implication satisfy
$$
p^2\le Qq^j\le Q2^{Q+2^{i+1}}\le(2^{Q+2^i})^2.
$$
The initial range already covers $q^j<Q$. Taking $i=\lfloor\log_2 x\rfloor+1$ for $x\ge1$ and enlarging an exponent gives one $O,C$ for every $x\in\mathbf N$,
$$
q^j\le2^x\Longrightarrow\operatorname{size}_O(a_{q,j})\le(x+2)^C.
$$
The growth is polynomial in the logarithmic scale.

[Digits](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Traces/Digits.lean#L10-L36) · [Order](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Traces/Size/Order.lean#L9-L53) · [Polynomial bounds](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Traces/Size/Polynomial.lean#L99-L101) · [Spread, contradiction and induction](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/FiniteGeneration/TraceField.lean#L85-L193)

### 4.4. From descriptions to purity

The parameter ring still permits transcendental elements. The small-trace-model argument constructs a pole from a hypothetical transcendental trace, contradicting eventual regularity. Algebraicity, height bounds and the moving-family denominator theorem then act together. For the padded lattice $R$ and weight bound $b$,

$$
\operatorname{tr}((R^\vee\otimes\chi_\ell^b)(\phi_q^j))
=q^{jb}\operatorname{tr}R(\phi_q^{-j}).
$$

The dual transposes the inverse and the cyclotomic character takes value $q$ on arithmetic Frobenius. Subtracting $kq^b$ for the added trivial summands at $j=1$ gives the small-integer conclusion for $q^b\operatorname{tr}M(\phi_q^{-1})$.

At this stage a fixed embedded number field suffices outside an exceptional set with counting function $\le X^c$ eventually for some $c<1$. For every $\varepsilon>0$ the maximum absolute value over complex embeddings is eventually $\le\exp(q^\varepsilon)$ there. Infinitely many exceptions are still possible.

Applying the result to a suitably twisted dual cancels the inverse-Frobenius factor. A further positive twist gives the integral-twist condition on forward traces. The summand argument uses the linear functional $\sum c_{ab}A_{ab}$ from Section 4.1 and irreducibility of the desired twisted trace on $G_F$. The quantitative input *UPlus* and arithmetic summand extraction give the exact weight and finite exceptional set of (3). These results supply more than the preceding height estimate.

[Algebraicity](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Algebraic/Main.lean#L51-L56) · [Heights and denominators](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Integrality/Main.lean#L30-L73) · [Small integers](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Purity/Defs.lean#L7-L24) · [Duality](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Kummer/ReductionToIntegrality.lean#L38-L57) · [Summand and polynomials](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/DeRham/Purity/Main.lean#L40-L74)

## 5. Theorem A — descending a cusp form

### 5.1. Which trace is induced?

After identifying the closures, set $\rho'=\chi_\ell^{-m}\otimes\rho$. Extend its trace by zero from the image of $G_F$ in $G_{\mathbf Q}$ to a function $\tau$. Then $\tau(1)=n$. Induction to $G_{\mathbf Q}$ is a later operation. The source gives continuity, the coefficient condition, arithmeticity and irreducibility of this trace on the subgroup.

At $v\mid p$ of residue degree $f$, normalize the complex eigenvalues of $\rho'(g_v^{-1})$ by dividing by $q_v^{w/2}$ to form $Z_v$. These entries have modulus one. In the rational Frobenius formulation the comparison uses $\iota(\tau(\psi^i))/(\sqrt p)^{iw}$ for the source’s element over $v$. When $i=fj$ the result is the $j$-th ordinary power sum of $Z_v$. Other indices vanish by the subgroup membership test and zero extension. Excluded places may receive arbitrary unitary filler values.

[Arithmetic twist](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/Geometric.lean#L15-L36) · [Zero extension](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Character/Reduction/Trace.lean#L46-L81) · [Power sums](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/Systems.lean#L48-L65)

### 5.2. The rational-field input

Write $B$ for the finite bad set of rational primes containing those ramified in $F$. Denote realization by a unitary isobaric system outside $B$ by $\operatorname{Aut}_B$. Descent needs $\operatorname{Aut}_B(\operatorname{Ind}_{F/\mathbf Q} Z)$ and

$$
\forall K/F,\quad
\operatorname{Aut}_{B\cup\operatorname{Ram}(K)}
\bigl(\operatorname{Ind}_{K/\mathbf Q}\operatorname{BC}_{K/F}Z\bigr).
\tag{4}
$$

Here $K$ runs through number fields with an $F$-algebra structure. The argument applies arithmetic induction after extending the ground field. It realizes an induced trace, decomposes it into irreducible constituents, and invokes *exists_exact_sum* on their common good set. The underlying rational construction uses auxiliary CM fields, twist bounds, small series and a converse theorem. The rational sum lemma gives forms tempered **almost everywhere**. The final normalized cusp form receives the stronger everywhere assertion separately.

[Definition of induced changes](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Descent/AutomorphicSystems.lean#L89-L94) · [Rational argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/Main.lean#L18-L46) · [Exact sum](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/GoodPrimes/Main.lean#L35-L49) · [Induction and changes](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Descent/GaloisCuspFormOfTrace.lean#L17-L53) · [Descent laws](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Descent/CuspForms.lean#L66-L93)

### 5.3. Why the pairing is integral

For $D_F(p)=\{v\mid p:f(v/p)=1\}$ put $I_Fx(p)=\sum_{v\in D_F(p)}x(v)$. Use the prime mean on bounded functions when the limit exists,

$$
M(a)=\lim_{s\downarrow1}
\frac{\sum_{p\ {\rm prime}}a(p)p^{-s}}{\log(1/(s-1))}.
$$

The required real pairing is
$$
\langle x,y\rangle_F=M\left(p\mapsto
\operatorname{Re}\sum_{v\in D_F(p)}x(v)\overline{y(v)}\right).
$$
A product of two induced first traces includes extra terms from distinct places over $p$.

**Pairing lemma.** For any two systems $Y,Z$ with bounded first traces $x,y$, assume both inductions are automorphic outside $B$ and both systems satisfy (4). Then $\langle x,y\rangle_F$ exists and is an integer.

Choose quadratic fields $K_j/F$ with signs $e_j(v)=\operatorname{splitCount}(K_j,v)-1$, where the count uses relative residue degree one. The signs are eventually $\pm1$. The prescribed splitting construction gives for $j\ne k$
$$
M\bigl(I_F(e_je_k)^2\bigr)=1.
$$

For $x$ the first trace of $Y$ one has
$$
I_F(xe_j)=I_{K_j}(\operatorname{tr}\operatorname{BC}_{K_j/F}Y)-I_F(x).
$$
Pair this difference with the analogous difference for $y$. All four resulting means are integral by the rational automorphic pairing theorem. Their signed sum $m_j$ is uniformly bounded by boundedness of the traces, the degree bound and the mean count of degree-one places. Some integer $m$ therefore occurs infinitely often.

On pairs of degree-one places write
$$
c(u,v)=\operatorname{Re}(x(u)\overline{y(v)}),\qquad
w_j(u,v)=e_j(u)e_j(v)-\mathbf1_{u=v}.
$$
The unwanted contribution is the pairing of $c$ with $w_j$. For $j\ne k$, expanding the mean of the sum of $w_jw_k$ gives $1-1-1+1=0$. The diagonal squared norms are bounded in mean by $4[F:\mathbf Q]$. Averaging $r$ distinct errors with $m_j=m$ thus gives mean square of the averaged coefficient vector at most $4[F:\mathbf Q]/r$. Cauchy–Schwarz against the bounded mean square of $c$ explains the limiting step formalized by the *obtuse* mean inequality. It yields $\langle x,y\rangle_F=m$ even though existence of that diagonal mean was initially unknown.

[Prime mean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/Completion/Systems.lean#L36-L38) · [Pairing and mean inequality](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Descent/AutomorphicSystems.lean#L44-L57) · [Quadratic fields](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Descent/QuadraticCharacters.lean#L129-L144) · [Integral mean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Descent/IntegralInnerProduct.lean#L30-L74) · [Four-term expansion](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Descent/CuspidalityCriterion.lean#L70-L89)

### 5.4. Choosing a constituent and recovering one place

The irreducible arithmetic trace has self-pairing one by the arithmetic mean theorem. Restrict the automorphic induction and decompose into cuspidal systems $Y_i$. The preceding lemma gives integers $m_i=\langle\operatorname{tr}Z,\operatorname{tr}Y_i\rangle_F$. Reciprocity for the pairing and positivity give $\sum_i m_i\ge1$. Choose $Y=Y_i$ with $m_i\ge1$. Both self-pairings are one.

For each $K/F$ there are at most $[F:\mathbf Q]$ degree-one places above $p$ and at most $[K:F]$ relative degree-one branches above each. Cauchy–Schwarz bounds the prime mean of the squared difference of the induced base-change traces by
$$
[F:\mathbf Q][K:F]^2(2-2m_i)\le0.
$$
The automorphic equality criterion applied to (4) gives equal induced multisets at every rational place outside $B\cup\operatorname{Ram}(K)$. This step uses the equality criterion for automorphic systems. A vanishing mean alone would not give pointwise equality.

Fix $v\mid p$ good, of residue degree $f$, and $j\ge1$. Choose a degree $N=fj+2$ extension unramified over $p$, with relative degrees $1,N-1$ above $v$ and degree $N$ above each other place over $p$. For $a\ne0$, the sum of $k$-th powers of its $d$-th roots vanishes unless $d\mid k$, when it is $d a^{k/d}$. At index $fj$ all branches except the first disappear. Equality reduces to
$$
f\sum_{z\in Z_v}z^j=f\sum_{z\in Y_v}z^j.
$$
Cancel $f$ and repeat. The positive power sums determine finite multisets of nonzero entries. The resulting unitary cusp form has rank $n$ by the zeroth power sum and $\tau(1)=n$.

**Control.** If $p$ splits in a quadratic $F$, the two assignments $(1,-1)$ and $(-1,1)$ to its two places have identical induced multisets. For $j=f=1$ take a cubic extension with splitting types $(1,2)$ and $(3)$ respectively above the two places. The square-root and cube-root sums vanish. The remaining first power sum is $1$ for the first assignment and $-1$ for the second. This local calculation explains the quantifier over extensions in (4).

[Self-pairing](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/EllipticTwists/Galois.lean#L127-L136) · [Selection](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Descent/CuspidalityCriterion.lean#L91-L106) · [Mean bound and separation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Descent/CuspidalityCriterion.lean#L19-L65) · [Prescribed splitting](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Descent/PrescribedSplitting.lean#L180-L186) · [Attachment](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Descent/Main.lean#L13-L18)

### 5.5. Restoring both normalizations

Let $\lambda$ be an inverse-Frobenius eigenvalue of $\rho$. For $\rho'$ it becomes $q_v^m\lambda$. The unitary parameter is $q_v^{m-w/2}\iota(\lambda)$. Twisting $\pi$ by $|\det|^{m-w/2}$ multiplies it by $q_v^{-m+w/2}$, since a uniformizer has absolute value $q_v^{-1}$. The result is (1). At infinity the parameter comparison supplies entries $(w-2a,0)$. The corresponding infinitesimal character becomes $(w/2-a)+(m-w/2)=m-a\in\mathbf Z$.

[Forward construction](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/Main.lean#L20-L44) · [Twist and powers](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/TateTwist.lean#L36-L57)

## 6. Theorem B — constructing a Galois representation

### 6.1. The cover and the companion

Write $P=\pi\otimes|\det|^x$ for unitary $\pi$ and real $x$. Every infinitesimal-character entry $z$ of $\pi$ satisfies $z+x\in\mathbf Z$. The adelic transfers of Section 3 furnish an ambient group, a cover and the realization of the relevant eigenforms. The cover comparison equates the project’s algebraic systems with systems meeting its Weil and compatibility conditions. Its one-prime consequence supplies the chosen $\ell$-adic realization.

The companion proof constructs a Weil function, decomposes the cover character, realizes pieces by the source’s motive objects and combines them into a continuous semisimple representation. Dimension control and agreement of Frobenius power traces recover the root multisets. The cover realization and continuous realization of the characters are separate substantive inputs.

The representation $r$ produced in the companion convention is dualized. For $r^\vee(g)=r(g^{-1})^{\mathsf T}$,
$$
\det(XI-r^\vee(g_v^{-1}))=\det(XI-r(g_v)).
$$
This accounts for the inverse in (1). The resulting existence assertion supplies a continuous $\rho_1$, a number field with an embedding, integral pure polynomials of natural weight $w$ and trivial inertia outside a finite set. Their complex roots divided by $q_v^{w/2}$ are the parameters of $\pi_v$.

[Cover input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/MainTheorems.lean#L13-L20) · [One prime](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AutomorphicForms/GeneralLinear/NumberFields/GaloisRepresentations/Reciprocity/AlmostAllPlaces.lean#L10-L30) · [Character pieces](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/Main.lean#L10-L43) · [Continuous realization](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Main.lean#L25-L48) · [Dualization](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/Existence.lean#L9-L32) · [Existence assertion](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/ExistenceStatement.lean#L7-L20)

**Change of definitions.** In the actual assembly the existence theorem is converted into *InfinitesimalCharacterComparison.Claim*. The cusp and Satake dictionaries then convert the claim into *AlgebraicFormsHaveRepresentations* in the language expected by the two-arrow proof. This translation explains the intermediate hypothesis appearing in the final assembly.

[To the comparison claim](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AutomorphicForms/GeneralLinear/NumberFields/GaloisRepresentations/Reciprocity/Existence.lean#L1-L4) · [Back to existence](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/ElementaryDefinition/Existence.lean#L11-L18) · [Use in reciprocity](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/ReciprocityOfExistence.lean#L8-L12)

### 6.2. Why the companion is irreducible and geometric

Apply pure-data automorphy from Section 5 to $\rho_1$. The result includes a unitary isobaric description with constituents tempered at almost all places and a criterion for irreducibility when it has one summand. If there are $s$ constituents, the prime-mean pairings satisfy $m_{ij}\ge0$ and $m_{ii}=1$. Matching with the original cusp form, whose self-pairing is one, gives
$$
1=\sum_{i,j}m_{ij}\ge\sum_i m_{ii}=s.
$$
The positive total excludes an empty sum. Hence $s=1$ and the criterion gives irreducibility.

The global arithmetic-to-de-Rham result now has all its hypotheses. The good polynomials supply finite ramification, integrality and purity. Each invariant subspace is zero or the whole space, so it has an invariant complement. The global reduction invokes local admissibility via *DeRhamLocal.loc* for every coefficient prime. The local identity and the period-ring argument behind admissibility are specialist inputs here.

[One-term proof and upgrade](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/IrreducibleGeometric.lean#L12-L76) · [Exact arithmetic hypotheses](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/Hypotheses.lean#L9-L24) · [Global theorem](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/Main.lean#L1-L7) · [Reduction](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/Reduction.lean#L11-L14) · [Local input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocalToGlobal/Main.lean#L25-L36)

### 6.3. Recovering the shift

Positive rank supplies an entry $z=w/2-a$. Since $z+x=b\in\mathbf Z$, we get $x=m-w/2$ with $m=a+b\in\mathbf Z$. Here the integer may be negative. Set $\rho=\chi_\ell^m\otimes\rho_1$. The geometric twist lemma preserves the required properties. Section 5.5 gives (1) for the originally specified $P$.

[Reverse construction](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/Main.lean#L46-L69) · [Geometric twists](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/TateTwist.lean#L59-L65)

## 7. Worked rank-one normalization in both directions

Take $F=\mathbf Q$, $\ell=5$ and $\rho=\chi_5^2$. This uses the classical fact that powers of the cyclotomic character are de Rham. The representation is continuous, one-dimensional and unramified at every finite $p\ne5$. For every such $p$,
$$
\rho(g_p)=p^2,\qquad \rho(g_p^{-1})=p^{-2}.
$$
Choose $m=2,w=0$. The normalized representation $\rho'=\chi_5^{-2}\rho$ is trivial. In (3) we may take $E=\mathbf Q$ and $P_p=X-1$. Its one root is integral and has modulus one under every embedding. The normalized power sums are all one. The unitary automorphic character with these parameters is the trivial character by uniqueness.

The returned automorphic representation is the idèle norm squared, $P=|\cdot|_{\mathbf A}^2$. The product formula makes it trivial on $\mathbf Q^\times$. For $\mathrm{GL}_1$ the proper-parabolic cuspidality condition is empty. Its archimedean infinitesimal entry shifts from zero to two and its value on a local uniformizer is $p^{-2}$. At $p=3$, both characteristic polynomials are $X-1/9$. The original weight is $-4$ since $|p^{-2}|^2=p^{-4}$.

Run the reverse construction starting from $P$. The unitary part is trivial and $x=2$. Choose the weight-zero polynomial system $X-1$ and its trivial companion. Dualizing preserves it. The recovered integral shift is $m=2$, giving $\chi_5^2$ back. This exhibits consistent witnesses in both directions. The theorem guarantees uniqueness of the final matching objects, without requiring uniqueness of the intermediate twist choices. The example also shows why the temperedness conclusion in Theorem C is attached to $\pi$.

## 8. Uniqueness, direct sums and local compatibility

### 8.1. From trace equality to one change of basis

Two cusp forms matching the same representation have equal almost-everywhere Hecke multisets. Isobaric strong multiplicity one and uniqueness of the cusp realization identify the forms. In the other direction, two continuous representations matching one form have equal Frobenius traces. Density and continuity extend equality to every group element.

Suppose the first representation is irreducible. The full matrix-span theorem makes its group-algebra map $\Phi:k[G_F]\to M_n(k)$ surjective for $k=\overline{\mathbf Q}_\ell$. Write $\Psi$ for the second map. If $\Psi(a)=0$, then for every $b$,
$$
\operatorname{tr}(\Phi(a)\Phi(b))=\operatorname{tr}(\Psi(a)\Psi(b))=0.
$$
Nondegeneracy of the trace pairing gives $\Phi(a)=0$. Hence $\ker\Psi\subseteq\ker\Phi$. The image of $\Psi$ surjects onto the $n^2$-dimensional matrix algebra. Equal rank forces surjectivity of $\Psi$ too. Reversing the argument identifies the kernels. Every automorphism of the resulting full matrix algebra is inner, giving a single conjugating matrix for all $g$.

For a semisimple direct sum, apply the cuspidal construction constituent by constituent. Characteristic polynomials multiply and Satake multisets add, with multiplicity. Conversely assemble the Galois constituents of an isobaric sum. Here the comparison of two continuous Galois representations assumes semisimplicity of **both**. The local direct-sum proof separately uses compatibility of the Weil–Deligne and Fontaine constructions, weights and Frobenius semisimplicity.

[Two uniqueness arguments](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/Uniqueness.lean#L53-L76) · [Matrix algebra](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/BrauerNesbitt.lean#L9-L61) · [Direct-sum assembly](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/AutomorphicForms/IsobaricReciprocity/Main.lean#L13-L19)

### 8.2. What the general local theorem says

For the normalized cuspidal pair the proof already obtains comparisons at every finite place. Away from $\ell$ it uses Weil–Deligne existence, a parameter trace comparison and weight bounds. Above $\ell$ it uses the coefficient condition, a Fontaine realization and partial traces of twists. The archimedean and Hodge weight comparisons enter separately. For any other matching cusp form uniqueness transports this package.

The arbitrary-field statement also considers geometric representations that need not be semisimple. Fix local Langlands data as in Section 1. Let $\psi$ be an isobaric family of parameters matching a geometric $\rho$ at almost every finite place. Its matching predicate uses a common multiset of unramified eigenvalues at degree $-1$ on the automorphic side and inverse arithmetic Frobenius on the Galois side.

At $v$ write $V=(r_V,N_V)$ for an associated local Weil–Deligne representation and $U=\psi_v=(r_U,N_U)$. The convention is $r_V(w)N_V=q_v^{\deg w}N_Vr_V(w)$. The local description is Grothendieck’s away from $\ell$ and Fontaine’s above $\ell$. The following rows are implications with the same starting hypotheses.

| Further hypothesis on $\rho$ | Conclusion at every finite place |
|---|---|
| None | An associated $V$ exists. Every such $V$ has the same Weil character as $U$ after applying $\iota$. Semistability is equivalent to trivial inertia on the Weil action of $U$. |
| Global semisimplicity | A single intertwiner identifies the Weil action **and** monodromy, without any Frobenius adjustment. |
| Global purity of weight $w$ | Comparison after the specified unipotent adjustment, local weight–monodromy purity for every degree $-1$ Frobenius, and $p_i+q_i=w$ in each archimedean Hodge basis. |
| Global semisimplicity or global purity | Unramifiedness away from $\ell$, or crystallinity above $\ell$, is equivalent to trivial Weil inertia **and** $N_U=0$. |

The general assertion also supplies half-integral central exponents of isobaric constituents, a Hodge basis, the two weight multisets for conjugate embeddings and the specified complex-conjugation sign relation. It does not impose a single purity weight on arbitrary mixed sums.

[Normalized local arguments](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/NumberFields/FinitePlaces.lean#L81-L118) · [Matching](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9398-L9401) · [Definitions and restrictions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/AllFields/WeilDeligne/Statement.lean#L15-L86) · [General conclusions and quantifiers](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/AllFields/WeilDeligne/Statement.lean#L93-L126) · [Inertia and unramifiedness](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8104-L8108)

**Three different strengths of comparison.** In general one has $\iota(\operatorname{tr}r_V(s))=\operatorname{tr}r_U(s)$ for every Weil element $s$. The proof uses the mixed-representation comparison after transport to a field model. For semisimple $\rho$ it additionally invokes exact isobaric compatibility and Frobenius semisimplicity, obtaining $X$ invertible over $\mathbf C$ with
$$
N_UX=X\iota(N_V),\qquad r_U(s)X=X\iota(r_V(s)).
$$

For pure $\rho$ the corresponding formula allows a factor $u^{\deg s}$ on the right of $\iota(r_V(s))$. Here $u-1$ is nilpotent and $u$ commutes with $\iota(r_V(\Phi))$ for some $\Phi$ of degree $-1$. The equation for $N$ is unchanged. This is the precise predicate *Semisimplifies*. The semisimple row has $u=1$.

The global predicate *Field.IsPure* for a fixed $\iota$ and integer $w$ asks that at **infinitely many** primes, every inverse-Frobenius root for every permitted lift satisfies $|\iota(\alpha)|^2=q_v^w$. The quantifier is “frequently in the cofinite filter.” Section 4 gives the stronger cofinite, all-embeddings conclusion for the normalized irreducible case. Local weight spaces $V_m$ use generalized eigenspaces with squared absolute value $q_v^m$ under all coefficient embeddings. For every degree $-1$ Frobenius the purity assertion is
$$
\sum_{i\in\mathbf Z}V_{w+i}=V,\qquad
N_V^i:V_{w+i}\xrightarrow{\sim}V_{w-i}\quad(i\ge0).
$$

Finally, for two geometric semisimple representations at possibly different coefficient primes matching the same isobaric family, compose their intertwiners $X,Y$ to that family. The map $Y^{-1}X$ identifies both actions and monodromy over $\mathbf C$. This is local independence for the specified matching pair.

[Global purity](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24164-L24167) · [Local purity](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8365-L8369) · [Three proof branches](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/AllFields/WeilDeligne/LocalGlobalCompatibility.lean#L64-L106) · [Inertia, Hodge data and independence](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/AllFields/WeilDeligne/LocalGlobalCompatibility.lean#L107-L142) · [Assembly](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/AllFields/WeilDeligne/Main.lean#L14-L19)

### 8.3. Worked rank-two comparison — what the trace forgets

Fix $q=q_v>1$. On a two-dimensional space take $r(s)=\operatorname{diag}(q^{\deg s},1)$, trivial on inertia. For $\deg\Phi=-1$ the two local pairs are
$$
r(\Phi)=\begin{pmatrix}q^{-1}&0\\0&1\end{pmatrix},\qquad
N_0=0,\qquad N_1=\begin{pmatrix}0&1\\0&0\end{pmatrix}.
$$
Both $N_i^2=0$. Since $r(s)N_1=q^{\deg s}N_1$ and $N_1r(s)=N_1$, the required relation holds for every $s$. Both traces are $q^{\deg s}+1$. In fact all Weil matrices agree.

Yet $\operatorname{rank}N_0=0$ and $\operatorname{rank}N_1=1$, so no simultaneous isomorphism exists. The first pair is unramified and the second has nonzero monodromy despite trivial Weil inertia. Their inertia-invariant kernels of monodromy have dimensions two and one. The corresponding determinants of $1-Tr(\Phi)$ on those spaces are $(1-q^{-1}T)(1-T)$ and $1-q^{-1}T$.

There is a further check on purity. The weights are $-2$ on the first basis vector and $0$ on the second. At center $w=-1$, $N_1$ identifies the weight-zero line with the weight-$-2$ line, whereas $N_0$ fails the bijection. These are local examples only. No assertion that both arise from the same global matching data is needed.

## 9. Where the formal assembly closes

The two-arrow theorem *fromInputs_of* is an implication. It consumes exact induction and transfers, existence of arithmetic Galois representations for algebraic forms over every number field, and the arithmetic-to-de-Rham theorem. Its ambient classes include *Borrowed*, elliptic-curve inputs, correspondence and modularity. The closing files supply the base hypotheses using soluble towers, a unitary trace formula result, local correspondence and totally real modularity.

The following sequence locates the use of each input. It also separates the cuspidal result from the later isobaric and general local theorems.

~~~text
EveryFieldAutomorphy.proportion → Vary.main → EF.heads.2
    ├─ exactInductionAndTransfers_holds → descent laws
    └─ exact → transfers → cover-based existence → comparison claim

base hypotheses + transfer laws + comparison claim + global de Rham
    → reciprocity_of_claim → Collection.Top.reciprocity
    → isobaricReciprocity and transport to parameter families
    → Place.result with mixed, semisimple and pure branches
~~~

[Base inputs](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/Assembly/MainTheorems/BaseHypothesesProof.lean#L1-L7) · [Global de Rham invocation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/Assembly/MainTheorems/ReciprocityFromHypothesisClasses.lean#L10-L21) · [Conditional assembly](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/Assembly/MainTheorems/Reciprocity.lean#L5-L9) · [Closing the claim](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/RankTwo/CombinedTheorems.lean#L15-L29) · [Galois-to-automorphic output](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L174-L176) · [Automorphic-to-Galois and local outputs](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L190-L196)

## 10. Boundaries of this reconstruction

The elementary steps developed here include the two scale changes, recovery of an exponential sum, extraction of a diagonal prime mean under the stated mean laws, separation of an individual place, both twists and the full matrix-algebra argument. The source supplies substantial theorems at the following points.

| Input | What the argument needs |
|---|---|
| Tower arithmetic and patching | The uniform count, simultaneous control, closed supports and arithmetic realization of Hecke occurrence |
| Analytic transfer | The tower implication, independence of trace multisets, functional equations and parameter identification |
| Geometry of sections | Weak-curve reduction, quantitative approximation, cancellation and denominator control |
| Purity and rational automorphy | Pole exclusion, arithmetic summand extraction, prime means and the converse theorem |
| Covers and companions | Existence of the covering models and continuous realizations of their characters |
| Local and global Hodge theory | The local identity, admissibility argument and the comparison of period and Weil–Deligne constructions |

These are obligations for a more extensive human account. Their use as inputs to this guide does not classify them as axioms in the development. A separate semantic audit is needed to identify the project’s formal objects with the intended classical ones at each interface.

For more detail on the local comparison, see the companion review drafts on [weight–monodromy and Frobenius semisimplicity](https://github.com/jawest/gln-verification/blob/d84437329af06679acdb0dbbdf833f0a5f166bbc/audit/neon-gln-automorphy/GLN-MONODROMY-AND-FROBENIUS-SEMISIMPLICITY.md) and [the common tower bounds](https://github.com/jawest/gln-verification/blob/d84437329af06679acdb0dbbdf833f0a5f166bbc/audit/neon-gln-automorphy/GLN-TOWER-LOCAL-BOUNDS.md).
