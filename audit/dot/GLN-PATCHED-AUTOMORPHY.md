# From patched Hecke occurrence to cuspidal automorphy

This draft chapter expands [§6 of the proof guide](GLN-PROOF-GUIDE.md#6-where-the-patched-automorphic-construction-enters). All Lean references below are pinned to upstream commit `9924a353b78b2920c20fdf585ae0e302d6206451`.

The purpose of patching here is to obtain automorphic representations whose unramified Hecke parameters match specified Galois data. The immediate output of the patched construction is considerably more abstract. It records the occurrence of Hecke eigenvalues in the homology of a complex.

There are two difficulties in passing from that statement to an automorphic representation. First, arithmetic cohomology can contain classes supported at the boundary of a noncompact locally symmetric space. Second, even a square-integrable harmonic eigenform can have a noncuspidal component.

The proof deals with these difficulties separately. A Hecke operator removes the boundary while preserving the desired eigensystem. Harmonic projection then gives an analytic realization of the eigenvalues. Finally, the structure of noncuspidal harmonic eigenforms identifies the obstruction to cuspidality.

An important distinction runs through the argument. The general patched comparison produces an **isobaric automorphic match**. The stronger conclusion that a particular eigensystem is cuspidal requires the exclusion of decompositions into two or more constituents.

## 1. What a patched point supplies

Fix an auxiliary prime $p$, a sufficiently deep level, the prescribed weight and local characters, and a point $x$ satisfying the lifting and ramification conditions of the construction.

The patched support condition gives a lift for which the prescribed Hecke polynomials occur. In particular, there is a degree $n$ and a nonzero homology class
$$
h\in H_n(C_{\mathrm{patch}})
$$
such that
$$
T_i h=\theta_x(T_i)h
$$
for the specified tame Hecke operators $T_i$.

The first useful consequence is elementary. For a complex $C$ with Hecke action and character $\theta$, the source defines *absence* by the condition
$$
\forall n,\quad
\exists T,\qquad
\theta(T)\ne 0
\quad\text{and}\quad
H_n(T)=0.
$$

The operator may depend on the degree. If the eigensystem occurs in degree $n$, such an operator cannot exist in that degree. Indeed,
$$
0=H_n(T)h=\theta(T)h,
$$
contradicting $h\ne0$.

The formalization first extends the eigenvector identity from the individual generators to their free algebra. This matters because occurrence is initially expressed through the generators, whereas the annihilating operator can be a combination of them.

Thus patched occurrence gives a precise statement that can be transported through subsequent comparisons. The eigensystem is **not absent**.

Sources: [Assembly/Statements.lean, lines 14–45](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/EveryField/Automorphy/Assembly/Statements.lean#L14-L45) and [PatchedOccurrence.lean, lines 13–47](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/EveryField/Automorphy/Assembly/PatchedOccurrence.lean#L13-L47).

## 2. Carrying occurrence to arithmetic cohomology

It is tempting to picture the rest of the argument as following one particular vector through a succession of complexes. The formal proof uses a more flexible strategy. It transports statements of absence in the reverse direction.

Write $Y$ for the characteristic-zero arithmetic complex appearing in the comparison. The first comparison has the logical form
$$
\operatorname{Absent}_Y(\theta)
\Longrightarrow
\operatorname{Absent}_{\mathrm{patch}}(\theta).
$$
Consequently, occurrence on the patched side rules out absence on the arithmetic side.

The next comparison begins with the Galois representation $r$ associated with the point and an identification of its coefficient field with $\mathbb C$. Outside a finite set $S_j$ containing the places above $p$, the Frobenius coefficients define a character $\theta'$ of the spherical Hecke algebra.

One must check that this is the same character that the patched construction detects. For a good place $v$ and index $k$, the comparison sends the corresponding generator to the spherical variable multiplied by
$$
(-1)^kq_v^{\binom{k}{2}},
$$
where $q_v$ is the residue-field cardinality. This factor is nonzero. The comparison map is therefore surjective on the spherical polynomial algebra, and the Frobenius compatibility identifies the two characters after composition.

This calculation permits an annihilating operator on the spherical side to be lifted back to an operator on the arithmetic complex without losing its nonzero eigenvalue.

The dévissage then proceeds through the pieces indexed by flags. In the relevant part of the proof, a vanishing statement for parabolic cohomology is transferred through the coefficient comparison, duality, and the chain models to give absence in the arithmetic complex. Negative chain degrees are handled separately by their vanishing.

The outcome is an implication of the following form. If the Frobenius system admitted no isobaric realization at all, the arithmetic eigensystem would be absent. The first comparison would then make it absent from patched homology, contradicting the nonzero class already obtained.

This explains the logical structure of the final assembly:
$$
\begin{aligned}
&\text{no isobaric realization}\\
&\quad\Longrightarrow\text{arithmetic absence}\\
&\quad\Longrightarrow\text{patched absence}\\
&\quad\Longrightarrow\text{contradiction}.
\end{aligned}
$$

The argument preserves the occurrence of a character. It does not require a canonical identification of the original patched vector with a particular differential form.

Sources: [DevissageToCohomology.lean, lines 66–137](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/EveryField/Automorphy/Assembly/DevissageToCohomology.lean#L66-L137), [lines 138–166](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/EveryField/Automorphy/Assembly/DevissageToCohomology.lean#L138-L166), and [Assembly/Main.lean, lines 10–24](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/EveryField/Automorphy/Assembly/Main.lean#L10-L24).

## 3. Removing the boundary without killing the eigenvalues

We now examine the cohomological argument underlying this comparison. This is where the passage from abstract occurrence to actual automorphic forms takes place.

Let $X$ denote the arithmetic locally symmetric space at the chosen level, with coefficient system $W$. Let $\mathbb T$ be the commutative Hecke algebra acting on its cohomology and let
$$
\theta:\mathbb T\longrightarrow\mathbb C,
\qquad
\mathfrak m=\ker\theta.
$$

Suppose that the desired system survives in degree $k$,
$$
H^k(X,W)_{\mathfrak m}\ne0,
$$
and that the cohomology of the proper parabolic pieces vanishes at $\mathfrak m$ in the sense required by the comparison theorem.

These assumptions express the geometric situation of interest. The eigenvalues occur globally, and the proper boundary pieces cannot account for them.

### A single operator for the boundary

For each nonempty flag $\sigma$ indexing a boundary piece and each relevant degree $j$, parabolic vanishing supplies an operator $t_{\sigma,j}$ such that
$$
\theta(t_{\sigma,j})\ne0,
\qquad
t_{\sigma,j}H^j(P_\sigma,W)=0.
$$

There are finitely many flag types and only finitely many degrees required in the argument. Taking their product gives a single operator $t_0$ satisfying
$$
\theta(t_0)\ne0
$$
and annihilating all the relevant parabolic cohomology groups simultaneously.

The significance of the first condition is that $t_0$ becomes invertible after localization at $\mathfrak m$. Its action can remove unwanted boundary contributions without removing the desired localized system.

Source: [FixedVectors.lean, lines 238–286](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/AutomorphicForms/Eigensystems/FixedVectors.lean#L238-L286).

### From parabolic vanishing to compact support

The geometric argument converts the cohomological annihilator into a statement about differential forms high in the cusps.

For each intersection of cusp regions, a homotopy along the cusp directions relates the behavior of forms there to the corresponding parabolic calculation. Mayer–Vietoris then combines these local statements. The gluing argument allows a power of the original operator,
$$
\tau=t_0^N,
\qquad
\theta(\tau)=\theta(t_0)^N\ne0.
$$

The resulting assertion has a useful form. Given a form $u$ whose derivative has compact support modulo the lattice, there is a correction $d\eta$ such that
$$
\tau u-d\eta
$$
has compact support modulo the lattice.

In particular, if $u$ is closed, the form
$$
\beta=\tau u-d\eta
$$
is closed, compactly supported modulo the lattice, and represents the cohomology class $\tau[u]$.

Thus the image of $\tau$ in ordinary cohomology lies in the image of compactly supported cohomology. This image is the interior cohomology.

The distinction matters because $X$ need not be compact. A class in ordinary cohomology does not automatically have a compactly supported representative.

Source: [FixedVectors.lean, lines 287–320](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/AutomorphicForms/Eigensystems/FixedVectors.lean#L287-L320).

## 4. Why the boundary must be removed a second time

The first application of boundary removal provides compact representatives. There is still a separate problem with their Hecke relations.

The image of $\tau$ lies in a finite-dimensional space by the finiteness theorem for interior cohomology. Since $\theta(\tau)\ne0$ and the localization at $\mathfrak m$ survives, finite-dimensional linear algebra supplies a genuine eigenclass in this image.

Choose a closed, compactly supported representative $\beta$ of such a nonzero eigenclass. Then
$$
[T\beta]=\theta(T)[\beta]
$$
for every $T\in\mathbb T$.

Equivalently, there is a primitive $u_T$ satisfying
$$
T\beta-\theta(T)\beta=du_T.
$$

The left-hand side has compact support because $\beta$ does and the relevant Hecke correspondences preserve compact support. This proves that $du_T$ has compact support. It gives no corresponding conclusion about $u_T$.

That gap becomes important when passing to $L^2$ theory. The harmonic projection argument uses orthogonality against derivatives of compactly supported test forms. An arbitrary primitive at infinity need not lie in the class of test forms to which the orthogonality argument applies.

Fortunately, the earlier boundary-removal statement was formulated for forms with compactly supported **derivative**. It therefore applies to $u_T$ itself.

For each $T$, choose a correction so that
$$
b_T=\tau u_T-d\eta_T
$$
has compact support modulo the lattice. Differentiating gives
$$
db_T=\tau\,du_T.
$$

Now take
$$
c=\tau\beta.
$$
The Hecke operators commute on the forms under consideration, so
$$
\begin{aligned}
db_T
&=\tau(T\beta-\theta(T)\beta)\\
&=Tc-\theta(T)c.
\end{aligned}
$$

Moreover,
$$
[c]=\theta(\tau)[\beta]\ne0.
$$

We have obtained all three properties needed for the analytic argument:
$$
\boxed{
\begin{gathered}
dc=0,\qquad [c]\ne0,\\
(T-\theta(T))c=db_T\quad\text{for every }T,\\
c\ \text{and every }b_T
\text{ have compact support modulo the lattice}.
\end{gathered}
}
$$

The second application of boundary removal has strengthened an eigenrelation in ordinary cohomology to an eigenrelation witnessed by compact primitives. The same operator $\tau$ works for the final representative $c$, independently of $T$.

The formal proof also handles primitives with components in several degrees by applying the construction degree by degree.

Sources: [FixedVectors.lean, lines 149–193](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/AutomorphicForms/Eigensystems/FixedVectors.lean#L149-L193) and [lines 321–368](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/AutomorphicForms/Eigensystems/FixedVectors.lean#L321-L368).

## 5. From compact primitives to a harmonic eigenform

The compactly supported form $c$ defines a square-integrable class. Consider the harmonic projection $P$ furnished by the analytic comparison.

The basic mechanism is now transparent. A derivative $db_T$ of a compactly supported primitive is orthogonal to the weakly harmonic space. Hence
$$
P(db_T)=0.
$$
Using compatibility with the Hecke action gives
$$
T(Pc)=P(Tc)=\theta(T)Pc.
$$

This is an equality of vectors. The exact error in the original cohomological eigenrelation has disappeared.

Two substantial analytic issues remain.

### Smoothness

Initially, the harmonic object is an $L^2$ class satisfying weak equations. To use automorphic representation theory, one needs a smooth representative with the required transformation laws.

The regularity proof passes from orthogonality against compactly supported exact and coexact test forms to weak differential equations on relative Lie algebra cochains. An Euler–Poincaré reproducing kernel fixes the resulting cochain. Convolution with that kernel gives a continuous representative and then a smooth one. The proof recovers the harmonic differential equations for this representative.

This is a substantive analytic ingredient. Compact support makes the projection argument applicable, but smoothness requires the additional reproducing-kernel machinery.

Source: [SquareIntegrableClasses.lean, lines 1307–1385](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/AutomorphicForms/DeRhamCohomology/SquareIntegrableClasses.lean#L1307-L1385).

### Nonvanishing

A second issue is whether projection has discarded the entire class.

The proof uses the pairing supplied by de Rham duality. The projection comparison preserves the relevant pairings of $c$ with complementary test classes. If its surviving harmonic contribution were zero, those pairings would vanish. Duality would then imply that $c$ was exact, contradicting the construction above.

In the actual totally complex argument, this nonvanishing check is performed after the noncuspidal remainder has been excluded.

Source: [DegreeBound.lean, lines 60–97](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/TotallyComplexCohomology/DegreeBound.lean#L60-L97).

## 6. Why the eigensystem is cuspidal under the stronger hypothesis

The harmonic projection comparison separates a cuspidal contribution $y$ from a noncuspidal remainder $\psi$. Both retain the relevant Hecke information, with the prescribed normalization.

Assume now that the target system cannot be expressed as an isobaric sum with at least two constituents.

Suppose that $\psi\ne0$. The theorem on noncuspidal harmonic eigenforms then supplies an isobaric description of its eigenvalues with at least two constituents.

The underlying representation-theoretic idea is that a noncuspidal form has a nonzero constant term along a proper parabolic. Refining the parabolic as far as possible while retaining a nonzero constant term leads to cuspidal data on the smaller general linear groups of its Levi subgroup. Since the original parabolic was proper, there are at least two blocks.

The resulting unramified parameters are obtained by combining those of the smaller blocks with the appropriate twists. The source explicitly checks the normalization of the Hecke eigenvalues, including the powers of $q_v$ introduced by the norm-character twist. These nonzero factors cancel when the isobaric description is translated back to the target normalization.

This contradicts the assumed exclusion of a multiple-constituent system. Therefore
$$
\psi=0.
$$

Duality now forces $y\ne0$. The extraction theorem for cuspidal vectors gives a cuspidal automorphic representation $\Pi$, together with a nonzero vector carrying the required local eigenvalues. The archimedean comparison determines its weight and constrains the cohomological degree.

The conclusion is a genuine statement about a cuspidal representation:
$$
\exists\Pi\ \text{cuspidal},\qquad
\Pi\text{ has the prescribed weight and local Hecke system}.
$$

The proof also obtains the degree bound
$$
b(E,n+1)\le k
\le b(E,n+1)+\ell_z(E,n+1)+1,
$$
using the notation of the source for the bottom degree and the additional degree range.

Source: [DegreeBound.lean, lines 26–36](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/TotallyComplexCohomology/DegreeBound.lean#L26-L36) and [lines 66–114](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/TotallyComplexCohomology/DegreeBound.lean#L66-L114).

### Two different isobaric statements

The distinction between the following assertions is essential to reading the overall proof.

| Assertion | Role in the argument |
|---|---|
| There is no isobaric realization with even one constituent. | The hypothesis used for contradiction in the patched comparison. It leads to absence and contradicts patched occurrence. |
| There is no isobaric realization with two or more constituents. | The stronger arithmetic condition used to exclude a noncuspidal remainder and extract a cuspidal representation. |

The source records this distinction through the second numerical argument of `IsIsobaricSystem`. The patched assembly uses `1`, while the cuspidal cohomology argument uses `2`.

Once the patched comparison establishes the existence of an isobaric system, the final Satake-parameter argument uses purity, unramifiedness away from $p$, and the Frobenius and twist comparisons to obtain the required automorphic match.

Sources: [Assembly/Statements.lean, lines 123–150](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/EveryField/Automorphy/Assembly/Statements.lean#L123-L150) and [IsobaricSum.lean, lines 59–159](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/EveryField/Automorphy/SatakeParameters/IsobaricSum.lean#L59-L159).

## 7. Returning to the patched support

The preceding argument explains the cohomological content of the comparison theorem used at a patched point.

The theorem `aut_of_mem` starts with a deep level $S$, a lift $x$, its ramification and weight conditions, and membership
$$
V.\Psi(S,\mathcal V',\delta,x,0).
$$
It concludes that $x$ satisfies the automorphic matching property `Aut D x`.

Its proof assembles several results:

1. Support membership supplies a lift with Hecke occurrence.
2. Occurrence rules out patched absence.
3. The comparison of complexes transports arithmetic absence to patched absence.
4. The cohomological dévissage turns failure of isobaric realization into arithmetic absence.
5. The Satake-parameter comparison converts the resulting isobaric realization into an automorphic match.

The construction of suitable support points is a further part of the argument. In the tower theorem, independent auxiliary points, local links, a Newton-type approximation, critical points, and closed supports are combined to reach the hypotheses of the automorphy comparison after suitable extension.

The roles of these arguments are complementary. Approximation and closedness establish membership in the appropriate support. The Hecke and cohomological comparison explains why that membership has an automorphic consequence.

Sources: [AutomorphicPoints.lean, lines 22–30](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/AutomorphicPoints.lean#L22-L30) and [TowerAutomorphy.lean, lines 36–67](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/TowerAutomorphy.lean#L36-L67).

## 8. Simultaneous transfer across the field tower

[Companion chapter: counting auxiliary forms and obtaining simultaneous transfer](GLN-AUXILIARY-COUNT.md).

The eventual application needs compatible automorphic data over several fields.

The proportion argument begins with a ground field, chooses a suitable auxiliary extension and prime, and constructs a tower in which the counting theorem supplies many eligible Galois representations. The construction imposes common conditions on these representations, including the local conditions needed by automorphy lifting.

Fix one representation $r$ supplied by this counting argument.

For each permitted intermediate field $K$, the proof applies the matching theorem to the corresponding restriction of the same $r$. Schematically, it obtains
$$
\forall K\text{ in the specified range},\qquad
\exists\Pi_K
\quad\text{matching}\quad
r|_{G_K}.
$$

The order of quantifiers is important:
$$
\exists r\quad\forall K\quad\exists\Pi_K.
$$

If the representation were chosen independently over each $K$, there would be no common Galois datum ensuring the desired relationship among the resulting unramified parameters.

The proof makes this common choice visible in the last lines of `proportion`. After unpacking a single counted representation and its eligibility data, it defines a matching statement `key` for a variable field $K$. It then uses that same statement first for the designated field and subsequently for the intermediate fields required by the theorem.

The resulting compatibility comes from restriction of a common Galois representation. It does not by itself assert a canonical identification of the automorphic representations over different fields.

Finally, the varying-prime argument uses this supply of simultaneous matches, together with further field and character constructions, to recover the induction data needed by the general transfer theorem.

Sources: [Proportion.lean, lines 14–44](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/Proportion.lean#L14-L44) and [VaryingPrime.lean, lines 77–133](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/VaryingPrime.lean#L77-L133).

## 9. What has been derived and what is supplied by deeper theorems

The central deduction can be followed without reproducing the full analytic or patching theory.

| Deduction | Substantial input used |
|---|---|
| A nonzero patched eigenclass contradicts absence. | The construction of a patched lift with Hecke occurrence. |
| Failure of isobaric realization implies arithmetic absence. | The comparison of complexes, parabolic cohomology calculations, duality, and dévissage. |
| One Hecke operator removes the boundary while preserving the desired character. | Parabolic vanishing, cusp contraction, and Mayer–Vietoris for germs at infinity. |
| A compact eigenclass has compact primitives after a further Hecke action. | The boundary-removal statement for forms with compactly supported derivative and finiteness of interior cohomology. |
| The projected class is a smooth harmonic eigenform. | Harmonic projection, the Euler–Poincaré reproducing kernel, and regularity theory. |
| The cuspidal contribution survives under the exclusion of decomposable systems. | De Rham duality, the classification of noncuspidal harmonic eigenforms, and extraction of cuspidal representations. |
| The matches hold simultaneously across the prescribed tower. | The counting theorem, local approximation, support closedness, and automorphy lifting. |

The especially useful observation is the second removal of the boundary. The first application produces a compact representative of the class. The second produces compact witnesses for every Hecke eigenrelation. Together they allow the patched occurrence argument to reach the analytic setting in which the eigenvalues can be realized by an actual automorphic form.

---

**Verification scope.** This chapter follows the pinned Lean declarations and their displayed proofs. It treats the deeper geometric, analytic, counting, and lifting theorems as inputs and does not independently re-prove them. No independent Lean build was performed for this reconstruction.
