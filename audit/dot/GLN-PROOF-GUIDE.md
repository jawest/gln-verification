# GLₙ reciprocity: a human-readable proof guide

*First reconstruction from [jawest/gln-verification at 9924a35](https://github.com/jawest/gln-verification/tree/9924a353b78b2920c20fdf585ae0e302d6206451).*

For the longer account, see the [integrated technical manuscript](GLN-RECIPROCITY-MANUSCRIPT.md), with both proof directions, the common transfer argument, local compatibility, and worked rank-one and rank-two examples.

The [transfer companion](GLN-TRANSFER-COMPANION.md) follows the two weak-induction steps, removes the auxiliary character family, and traces exact induction, base change, and tensor transfer through the pinned source.

The central claim is that two apparently different kinds of arithmetic data describe the same objects. On one side are representations of the absolute Galois group of a number field. On the other are automorphic representations of general linear groups. Their common language consists of characteristic polynomials at finite primes.

The proof has two principal constructions. One converts automorphic eigenvalues into continuous $\ell$-adic representations through a theory of covers. The other uses automorphy lifting, auxiliary fields and descent to recover automorphic representations from Galois data. Both constructions depend on a substantial common theory of automorphic transfers.

This draft explains that architecture and the mathematical work performed by its main transitions. It incorporates the [reported MIT results](https://math.mit.edu/~drew/gln/): `con-leche --compare` accepted both reciprocity statements against the pinned challenge, and `nanoda` accepted the solution export. These checks do not certify this separate reconstruction. It is a reconstruction of the mathematics, without a new certification of the formalization or its equivalence to every conventional formulation of Langlands reciprocity.

---

## 1. The theorem and its normalization

Let $F$ be a number field, let $n\geq1$, and choose a prime $\ell$ together with a field isomorphism
$$
\iota:\overline{\mathbf Q}_{\ell}\longrightarrow\mathbf C.
$$

Consider continuous representations
$$
\rho:G_F\longrightarrow\mathrm{GL}_n(\overline{\mathbf Q}_{\ell})
$$
which are unramified outside finitely many primes and de Rham at the primes above $\ell$. These are called geometric in the statement.

The automorphic objects are L-algebraic cuspidal representations of $\mathrm{GL}_n(\mathbf A_F)$. The L-algebraicity condition requires that the entries of the archimedean infinitesimal-character multisets be integers at every embedding $F\hookrightarrow\mathbf C$. Repeated entries are allowed.

The irreducible version of reciprocity asserts that every such irreducible geometric representation has a unique corresponding L-algebraic cuspidal representation, and conversely.

For almost every finite place $v$, with residue cardinality $q_v$, their relationship is
$$
\iota\!\left(\det(X-\rho(\mathrm{Frob}_v^{\mathrm{geom}}))\right)
=\prod_{j=1}^{n}(X-\alpha_{v,j}),
$$
where the $\alpha_{v,j}$ are the Satake parameters of the automorphic representation.

The convention matters. The source takes an arithmetic Frobenius lift $g$, characterized by reduction to $x\mapsto x^{q_v}$, and evaluates $\rho(g^{-1})$. For an unramified principal-series parameter with exponents $z_j$, the corresponding Satake entries are $q_v^{-z_j}$.

The full statement also includes local compatibility, weight information and uniqueness. Its extension to semisimple representations replaces a single cuspidal representation by an isobaric multiset of cuspidal constituents.

**Primary statements:** [Challenge.lean:4339–4402](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L4339-L4402), [22460–22476](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22460-L22476), [23721–23730](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23721-L23730). The assembled results appear in [Results/Main.lean:174–196](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L174-L196).

## 2. A small example

Take $F=\mathbf Q$ and let $\chi$ be the quadratic character associated with $\mathbf Q(i)/\mathbf Q$. Consider
$$
\rho=\mathbf1\oplus\chi.
$$

This representation has finite image. Its two constituents are geometric and have weight zero. At an odd prime $p\ne\ell$, its characteristic polynomial is
$$
P_p(X)=(X-1)(X-\chi(p)).
$$

| Prime | $\chi(p)$ | Frobenius polynomial |
|---|---:|---|
| $5$ | $1$ | $(X-1)^2$ |
| $7$ | $-1$ | $X^2-1$ |
| $13$ | $1$ | $(X-1)^2$ |

Class field theory identifies the two characters with automorphic characters of $\mathrm{GL}_1$. Their isobaric sum gives the corresponding rank-two automorphic system.

This example illustrates three features of the general theorem. Eigenvalues are counted with multiplicity, the correspondence preserves direct sums, and reducibility is detected by the number of cuspidal constituents.

The challenge in higher rank is to produce the individual constituents when class field theory alone cannot do so.

## 3. The common architecture

The two directions fit together as follows.

```text
                 Automorphic transfer theory
           induction · base change · tensor products
                        /              \
                       /                \
       Algebraic automorphic         Geometric Galois
            representation              representation
                  │                            │
        normalized eigenvalues        arithmetic twist
                  │                            │
         representation of a          induced systems over Q
             cover group                       │
                  │                    descent using auxiliary
          ℓ-adic companions                    fields
                  │                            │
          geometric and                  cuspidal system
          irreducible lift                     │
                  └──────────────┬─────────────┘
                                 │
                     matching at good primes
                                 │
                uniqueness · local compatibility
                       direct sums · weights
```

The dependency on transfers deserves emphasis. In the source, the theorem that closes the two directions takes exact induction and transfer results as inputs. The repository supplies these through its every-field machinery.

See [TransferTheorems.lean:1–4](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/Assembly/MainTheorems/TransferTheorems.lean#L1-L4), [ExactConditional.lean:7–17](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Transfers/ExactConditional.lean#L7-L17) and [Reciprocity.lean:5–9](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/Assembly/MainTheorems/Reciprocity.lean#L5-L9).

There are familiar ingredients here, including Chebotarev density, character theory, local Langlands, strong multiplicity one and properties of parabolic induction. The claimed generality of the transfer machinery, the cover construction and the automorphy argument constitutes the exceptional mathematical burden of the work.

---

## 4. From automorphic forms to Galois representations

### 4.1. Put the eigenvalues into arithmetic normalization

Start with an L-algebraic cuspidal representation $P$. Separate its real determinant twist from a unitary cuspidal representation $\pi$.

Write $\alpha_v$ for the multiset of normalized Satake parameters of $\pi$. The first task is to find a nonnegative integer $a$ such that the rescaled polynomials
$$
Q_v(X)=\prod_{\alpha\in\alpha_v}
       (X-q_v^{a/2}\alpha)
$$
have coefficients in one number field $E$, with algebraic-integer roots whose conjugates all have absolute value $q_v^{a/2}$.

This is the source's `IsWeil` condition. Its compatible-system condition additionally requires that for every prime $\ell$ and every embedding $E\hookrightarrow\overline{\mathbf Q}_\ell$, these polynomials are realized at almost every place by a continuous Galois representation of the correct rank.

These two requirements account for considerably more than finding separate algebraic eigenvalues at individual places.

See [Challenge.lean:20415–20428](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L20415-L20428).

### 4.2. Encode an automorphic system by a cover

The source develops a structure carrying groups, distinguished Frobenius classes, archimedean data and operations associated with extensions of number fields.

A cover representation assigns a unitary matrix to each element of the associated group. At almost every finite place, the eigenvalues of the distinguished Frobenius element reproduce the prescribed automorphic parameters.

At this point the representation is complex and unitary. Its group is supplied by the cover construction. Passing to the absolute Galois group and to an $\ell$-adic coefficient field is a further mathematical problem.

The decisive equivalence used by the proof is
$$
\text{algebraic automorphic system}
\quad\Longleftrightarrow\quad
\text{Weil system with compatible adic realizations}.
$$

The proof of this equivalence composes two intermediate comparisons. One identifies automorphic algebraicity with a weighted cover representation. The other identifies those cover representations with the arithmetic systems above.

See [AlmostAllPlaces.lean:10–24](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AutomorphicForms/GeneralLinear/NumberFields/GaloisRepresentations/Reciprocity/AlmostAllPlaces.lean#L10-L24) and the explicit [cover statement](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L15347-L15351).

### 4.3. Construct an adic companion

[Chapter 4A: the cover-to-companion construction](https://github.com/jawest/gln-verification/blob/519dca19ba9f0d0a3cf91ed569279f3203b4eac2/audit/neon-gln-automorphy/COVER-COMPANIONS.md) is a separate source reconstruction, including the exact translate-basis and Frobenius-power arguments.

This is one of the principal original constructions requiring a full expanded exposition.

The source passes to an appropriate quotient of the cover, supplies local Frobenius-class data, and uses the prescribed Weil conditions to construct character data admitting an adic realization.

The character is decomposed into pieces. Arithmetic companions are obtained for these pieces and their characters are added. A continuous semisimple $\ell$-adic representation realizes the resulting character.

The comparison is strong enough to provide identities for powers of Frobenius. Consequently, if the cover matrix has eigenvalues $\lambda_1,\ldots,\lambda_n$, the constructed representation has the corresponding power traces
$$
\operatorname{tr}(\rho(g)^j)
=\lambda_1^j+\cdots+\lambda_n^j.
$$
In characteristic zero these power sums determine the characteristic polynomial. The proof also transports the eventual inertia-triviality condition.

The relevant construction is visible in [Companions/Representations/Main.lean:10–33](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/Main.lean#L10-L33) and [Companions/Main.lean:25–48](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Main.lean#L25-L48).

The assembly at [CoverTheorems.lean:79–98](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Assembly/CoverTheorems.lean#L79-L98) explicitly uses the companion property. Its implementation begins at [Purity/Companions.lean:8–13](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Assembly/Purity/Companions.lean#L8-L13).

The difficult issue here is the production of the arithmetic character pieces in the first place. Ordinary linear algebra explains the final passage from traces to polynomials. It does not establish the preceding character-realization theorem.

### 4.4. Recover irreducibility and the de Rham condition

[Chapter 4B: the geometric upgrade](https://github.com/jawest/gln-verification/blob/519dca19ba9f0d0a3cf91ed569279f3203b4eac2/audit/neon-gln-automorphy/GEOMETRIC-UPGRADE.md) is a companion draft, tracing the global arithmetic-to-de-Rham input and the reverse-automorphy step. The [local-to-global contradiction appendix](https://github.com/jawest/gln-verification/blob/519dca19ba9f0d0a3cf91ed569279f3203b4eac2/audit/neon-gln-automorphy/DE-RHAM-CONTRADICTION.md) details the normalized pairing bounds. These links point to the review branch’s pinned revision, not to merged or rechecked source.

Having constructed an adic realization, the proof must still establish geometricity and irreducibility in the formulation of the theorem.

The proof obtains unramifiedness outside a finite set directly from the polynomial construction. It applies its arithmetic-to-de-Rham theorem to the pure integral system, and its automorphic descent argument to the constituents of that system.

If the representation had more than one irreducible constituent, their automorphic realizations would produce a multiple-constituent isobaric system matching the original cusp form. The one-constituent criterion excludes this.

See [IrreducibleGeometric.lean:42–76](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/IrreducibleGeometric.lean#L42-L76).

Finally, the proof reverses the initial normalization. The dual representation corrects the Frobenius convention, and the integrality of the original archimedean parameters permits the required integral Tate twist.

These operations are explicit in [Existence.lean:14–30](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/Existence.lean#L14-L30) and [Main.lean:46–68](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/Main.lean#L46-L68).

---

## 5. From Galois representations to automorphic forms

### 5.1. Reduce to a normalized arithmetic trace

[Read the companion chapter on arithmetic normalization.](GLN-ARITHMETIC-NORMALIZATION.md)

Start with an irreducible geometric representation $\rho$. The proof produces integers $m,w\geq0$ and passes to
$$
\rho'=\rho\otimes\chi_\ell^{-m},
$$
where $\chi_\ell$ is the cyclotomic character.

The twisted representation has the arithmetic properties required by the trace construction. Dividing the relevant Frobenius eigenvalues by $q_v^{w/2}$ produces a normalized system $Z_v$ of eigenvalues of absolute value one at good primes.

The goal becomes the construction of a unitary cusp form $\pi$ realizing these multisets. The original automorphic representation is then
$$
P=\pi\otimes|\det|^{m-w/2}.
$$

This normalization is specified directly in [AutomorphicToGalois/Main.lean:27–44](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/Main.lean#L27-L44).

The passage from an arbitrary irreducible geometric representation to an arithmetic twist is already a major input. It goes beyond the formal manipulation of a cyclotomic character.

### 5.2. Induce to the rationals

The source first constructs automorphic data corresponding to the induced system over $\mathbf Q$. It repeats the construction after base change to auxiliary extensions $K/F$.

On the Galois side, induction merges the data at places above a common rational prime. On the automorphic side, induction produces an isobaric system. The argument needs to identify which constituent of the resulting system belongs to the original field and representation.

This is precisely where the all-weights proof uses its descent laws.

See [GaloisCuspFormOfTrace.lean:17–51](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Descent/GaloisCuspFormOfTrace.lean#L17-L51).

### 5.3. Find a cuspidal constituent by an inner product

Let
$$
t_Z(v)=\sum_{\alpha\in Z_v}\alpha.
$$

The source develops a prime-mean inner product on these trace functions. Irreducibility supplies the normalization
$$
\langle t_Z,t_Z\rangle=1.
$$

Restrict the induced automorphic system back to $F$, and decompose it into cuspidal systems $Y_i$. For suitable normalized trace functions, the proof shows that the pairings
$$
m_i=\langle t_Z,t_{Y_i}\rangle
$$
are integers. Their sum is at least one, so one of them is positive.

Each normalized cuspidal constituent also has self-pairing one. Consequently,
$$
\langle t_Z-t_{Y_i},t_Z-t_{Y_i}\rangle
=2-2m_i\leq0.
$$
Positivity forces equality.

The source then transports this equality through induction after auxiliary base changes. Its estimates control the induced mean-square difference by a constant times the original difference, which is zero.

See [CuspidalityCriterion.lean:19–38](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Descent/CuspidalityCriterion.lean#L19-L38) and [91–106](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Descent/CuspidalityCriterion.lean#L91-L106).

### 5.4. Separate individual primes

Equality after induction leaves an ambiguity. Several places of $F$ may lie over the same rational prime.

The proof resolves it by a particularly concrete use of auxiliary extensions.

Fix a good place $v$ with residue degree $f_v$, and fix a positive integer $j$. Choose an auxiliary extension $K/F$ having a distinguished degree-one place above $v$, while the other relevant places have relative residue degrees greater than $f_vj$.

For an induced system, the contribution from a place of residue degree $d$ to the $k$-th power trace vanishes unless $d\mid k$. Taking $k=f_vj$ therefore isolates the distinguished place.

The induced power trace reduces to
$$
f_v\sum_{\alpha\in Z_v}\alpha^j.
$$

The same computation applies to $Y_i$. Equality of the induced systems thus gives equality of the individual power traces at $v$, for every $j$. The multisets themselves agree.

This argument is written out in [CuspidalityCriterion.lean:41–65](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Descent/CuspidalityCriterion.lean#L41-L65).

It completes the descent once the induced automorphy statements and the inner-product laws are available.

---

## 6. Where the patched automorphic construction enters

[Companion chapter: from patched Hecke occurrence to cuspidal automorphy](GLN-PATCHED-AUTOMORPHY.md).

The previous section used induction, base change and tensor-product operations over arbitrary number fields. Establishing that generality is a separate, substantial part of the proof.

The dependency runs through
$$
\texttt{ReciprocityAllWeights.exact}
\longleftarrow
\texttt{ArtinAllFields.EF.heads.2}
\longleftarrow
\texttt{EveryFieldAutomorphy.Input}.
$$

See [Exact.lean:1–4](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Transfers/Exact.lean#L1-L4) and [EveryField/Main.lean:10–19](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Main.lean#L10-L19).

### 6.1. Construct a sufficiently rich supply of auxiliary representations

The automorphy-lifting argument works at an auxiliary prime $p$, with carefully selected CM fields, weights, levels and representations.

The representations entering its counting argument satisfy restrictive conditions. These include conjugate duality, unramifiedness away from $p$, residual congruences, a full matrix-span condition, prescribed ordinary behavior at selected places and a further local reachability condition.

The counting statement asserts a lower bound
$$
\delta\,T(e)^{N(N+1)/4}
$$
for the number of eligible points at sufficiently large levels, for some $\delta>0$ and a selected tower.

The constants and tower belong to the auxiliary construction. The statement does not provide a universal positive proportion independent of every field, rank and weight.

See [CountDefs.lean:21–39](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/CountDefs.lean#L21-L39).

### 6.2. Find automorphic points on patched supports

The patched construction compares a family of $p$-adic representations with supports arising from arithmetic complexes.

Its intermediate theorem has two essential requirements.

First, after suitable further extension, critical points must occur frequently enough to allow approximation subject to the prescribed local conditions.

Second, sufficiently deep levels must provide closed supports together with a classicality comparison. The latter turns the relevant support points into genuine characteristic-zero automorphic data.

These requirements are stated explicitly in [Automorphy/Statement.lean:8–22](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/Statement.lean#L8-L22).

The source constructs the comparison using a block of patched data, varying classical weights and small-slope control. It then combines local approximation, independence of auxiliary points, a Newton-type argument and the closedness of the supports.

The main transitions appear in [Supports.lean:10–19](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/Supports.lean#L10-L19) and [TowerAutomorphy.lean:36–67](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/TowerAutomorphy.lean#L36-L67).

The conversion from occurrence in the patched construction to automorphic matching is assembled in [AutomorphicPoints.lean:22–30](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/AutomorphicPoints.lean#L22-L30).

### 6.3. Why cohomological occurrence gives an automorphic form

Earlier audits traced this transition in the totally complex cohomology argument.

A localized cohomology class away from proper parabolic support is given a compactly supported representative. Boundary removal uses contraction along cusp directions and Mayer–Vietoris on intersections of cusp regions.

The argument applies boundary removal a second time to the primitives in the Hecke eigenrelations. This produces
$$
(T-\theta(T))c=db_T
$$
with both $c$ and $b_T$ compactly supported modulo the lattice.

Projection in $L^2$ then produces a harmonic eigenform. An Euler–Poincaré reproducing kernel supplies smoothness. The noncuspidal remainder would have a proper nonzero constant term. Choosing a maximally refined surviving constant term produces cuspidal data on smaller Levi blocks, and hence an isobaric eigenvalue system with at least two constituents.

Where the arithmetic hypotheses exclude such a system, the cuspidal component must survive.

The core sources are [FixedVectors.lean:287–377](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/AutomorphicForms/Eigensystems/FixedVectors.lean#L287-L377), [SquareIntegrableClasses.lean:1307–1385](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/AutomorphicForms/DeRhamCohomology/SquareIntegrableClasses.lean#L1307-L1385) and [DegreeBound.lean:55–114](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/TotallyComplexCohomology/DegreeBound.lean#L55-L114).

### 6.4. Obtain simultaneous transfers

The counting argument and automorphy-lifting argument are combined for intermediate fields in a selected tower. The same eligible representation is used throughout the specified range of fields, with the matching theorem applied separately over each field.

The proof subsequently varies the auxiliary prime to recover the desired induction data.

See [Proportion.lean:14–44](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/Proportion.lean#L14-L44) and [VaryingPrime.lean:77–133](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/VaryingPrime.lean#L77-L133).

This explains why patching is relevant even in the all-weights theorem. It supplies a general transfer mechanism that the final descent argument consumes. The final descent does not individually patch every arbitrary geometric representation appearing in the theorem.

---

## 7. Uniqueness and the general semisimple case

Once both constructions produce matching objects, the final deductions are comparatively familiar.

On the Galois side, equality of Frobenius characteristic polynomials at almost every prime gives equality of characters by Chebotarev density. Brauer–Nesbitt then identifies the semisimple representations.

On the automorphic side, strong multiplicity one and uniqueness of isobaric decomposition identify the automorphic objects.

For
$$
\rho=\bigoplus_i\rho_i,
$$
construct the corresponding cuspidal representations $\pi_i$ and form
$$
\Pi=\boxplus_i\pi_i.
$$
At every good prime the characteristic polynomial of a direct sum is the product of the constituent characteristic polynomials. The Satake multiset of the isobaric sum is their multiset union.

The source also assembles the local Weil–Deligne and $p$-adic Hodge comparisons constituent by constituent. See [IsobaricReciprocity/Main.lean:14–19](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/AutomorphicForms/IsobaricReciprocity/Main.lean#L14-L19) and [Challenge.lean:19504–19516](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19504-L19516).

The semisimplicity qualification is indispensable. Frobenius characteristic polynomials alone cannot recover arbitrary nonsplit extension classes.

## 8. What has been reconstructed and what remains

| Part of the argument | Present status |
|---|---|
| Geometricity, L-algebraicity and Frobenius normalization | Definitions traced |
| Semisimple and cuspidal versions | Statements and assembly traced |
| Automorphic system to cover representation | Intermediate equivalence identified |
| Cover representation to adic companion | Character realization and power-trace mechanism located |
| Arithmetic twist of a geometric representation | Major separate theorem used |
| Descent from induced systems | Explicit prime-mean and auxiliary-field argument reconstructed |
| Patched automorphic supports | Dependency and construction outline traced |
| Boundary removal and harmonic projection | Substantive analytic steps reconstructed in earlier reviews |
| Noncuspidal remainder | Constant-term and isobaric extraction traced |
| Exact formal challenge | MIT con-leche comparison and nanoda replay passed; other runs are tracked separately |

The most important distinction for the eventual exposition is between the familiar deductions and the exceptional inputs. Recovering a characteristic polynomial from traces, assembling direct sums and applying multiplicity one are recognizable standard arguments. Constructing the cover companions, establishing arithmetic purity from geometricity, and obtaining sufficiently large patched automorphic supports require independent mathematical explanations at substantially greater depth.

The formal check resolves a different question from whether those constructions have been translated faithfully into conventional mathematical language. This draft leaves that distinction explicit.

---

## Next chapter to develop

### Chapter 4A — The companion theorem for weighted cover representations

This is the most useful next expansion without duplicating the earlier patching and cohomology reviews.

Begin with a weighted representation $R$ of a cover group, its distinguished Frobenius classes and the Weil constraints on its characteristic polynomials. End with a continuous semisimple $\ell$-adic representation whose characteristic polynomials agree at almost every finite place.

The central mathematical problem is to explain exactly how the source constructs the arithmetic characters used by `exists_matches` and `exists_sum`, why they have the required adic continuity, and how irreducibility survives the construction.

The recommended starting point is [Companions/Representations/Main.lean:10–46](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/Main.lean#L10-L46), following `exists_weilFunction`, `exists_motives`, `exists_motive` and the character-piece decomposition down to their actual constructions.

A complete chapter should include the rank-one finite-character control, the general power-trace calculation, and an explicit accounting of the hypotheses on the cover and its Frobenius classes. The subsequent conversion from the companion into a geometric representation belongs to the following chapter.
