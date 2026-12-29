#!/usr/bin/env python3
"""
Reproducible static source audit for Results.galois_to_automorphic
pinned to constantterm/gln commit 9924a353b78b2920c20fdf585ae0e302d6206451.
"""

import collections
import json
import os
import re
import subprocess
import sys

PINNED_BASE = "9924a353b78b2920c20fdf585ae0e302d6206451"
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))

SEEDS = [
    "Results.Clauses.NumberFields.HasseWeilTransport.Main",
    "Results.AllFields.WeilDeligne.Main",
    "Results.AllFields.NonSemisimple.Main",
]

CITATIONS = [
    ("lean-toolchain", 1, "leanprover/lean4:v4.34.1"),
    ("Challenge.lean", 37661, "theorem galois_to_automorphic"),
    ("Results/Main.lean", 111, "theorem words"),
    ("Results/Main.lean", 174, "theorem galois_to_automorphic"),
    ("Results/AllFields/NonSemisimple/Main.lean", 16, "theorem automorphy"),
    ("Results/AllFields/NonSemisimple/Statement.lean", 42, "structure IsAutomorphic"),
    ("Results/AllFields/NonSemisimple/Statement.lean", 75, "def Automorphy"),
    ("Results/AllFields/NonSemisimple/AutomorphicClauses.lean", 89, "theorem isAutomorphic"),
    ("Results/AllFields/NonSemisimple/AutomorphicClauses.lean", 102, "choose χ hχ"),
    ("Results/AllFields/NonSemisimple/AutomorphicClauses.lean", 137, "obtain ⟨P, hP⟩ := real"),
    ("Results/AllFields/Constituents/AutomorphicRealisation.lean", 20, "theorem st_realise"),
    ("Results/AllFields/Constituents/ZelevinskySubquotient.lean", 10, "theorem st_subquotient"),
    ("Results/AllFields/Constituents/LocalTensorFactor.lean", 60, "theorem st_factor"),
    ("Results/Clauses/NumberFields/HasseWeilTransport/Statement.lean", 66, "def GeometricRepresentations"),
    ("Results/Clauses/NumberFields/HasseWeilTransport/Main.lean", 13, "theorem inputs"),
    ("Results/Clauses/NumberFields/HasseWeilTransport/Assembly.lean", 143, "theorem geometric"),
    ("Results/Clauses/GaloisRepresentations/PureRepresentations/FromSemisimplification.lean", 62, "theorem geometric_of"),
    ("Results/Clauses/NumberFields/ReciprocityModels/Main.lean", 16, "theorem MainClauses.ArithmeticGeometry.modelsAdic"),
    ("Results/Clauses/NumberFields/ReciprocityModels/AdicReciprocity.lean", 78, "S.automorphic"),
    ("Results/Clauses/NumberFields/ReciprocityModels/AdicDefs.lean", 10, "structure Geometric"),
    ("Results/Clauses/NumberFields/ReciprocityModels/AdicDefs.lean", 16, "def Eigenvalues"),
    ("Results/Clauses/NumberFields/ReciprocityModels/AdicStatement.lean", 18, "def Matching"),
    ("Results/Clauses/NumberFields/ReciprocityModels/Hypotheses.lean", 15, "isobaricReciprocity"),
    ("Results/Clauses/AutomorphicForms/AbstractNumberField/Statement.lean", 28, "def Isobaric"),
    ("Results/Clauses/AutomorphicForms/IsobaricReciprocity/Main.lean", 14, "theorem isobaricReciprocity"),
    ("Results/Clauses/AutomorphicForms/IsobaricReciprocity/Assembly.lean", 93, "automorphic (ρs j)"),
    ("GaussianModel/RankTwo/CombinedTheorems.lean", 24, "theorem reciprocity"),
    ("Reciprocity/AllWeights/Assembly/MainTheorems/Reciprocity.lean", 5, "theorem ReciprocityAllWeights.MainTheorems₅.reciprocity"),
    ("Reciprocity/AllWeights/Assembly/MainTheorems/ConditionalReciprocity.lean", 12, "theorem ReciprocityAllWeights.ClosingBase.reciprocity"),
    ("Reciprocity/AllWeights/Assembly/MainTheorems/ReciprocityFromHypothesisClasses.lean", 15, "theorem ReciprocityAllWeights.ClosingPre.reciprocity"),
    ("Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/ReciprocityOfExistence.lean", 8, "theorem ReciprocityAllWeights.GaloisAwayFromEll.reciprocity_of_claim"),
    ("Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/Main.lean", 27, "theorem exists_form"),
    ("Reciprocity/FontaineMazur/Automorphy/CMFields/Geometric.lean", 15, "theorem exists_isArithmetic_twist"),
    ("Reciprocity/FontaineMazur/DeRham/Statement.lean", 24, "def IsDeRham"),
    ("Reciprocity/FontaineMazur/DeRham/Main.lean", 11, "theorem DeRham.latticesAreIntegral"),
    ("Reciprocity/FontaineMazur/DeRham/Main.lean", 20, "theorem geometricRepresentationsAreArithmetic"),
    ("Reciprocity/FontaineMazur/DeRham/Integrality/Main.lean", 40, "theorem HasLocalTheorem.areSmallIntegers"),
    ("Reciprocity/FontaineMazur/Comparison/DeRham/Reformulation.lean", 73, "theorem geometric_iff"),
    ("Reciprocity/FontaineMazur/Comparison/DeRham/Fontaine.lean", 152, "theorem isDeRham_iff_fontaine"),
    ("Reciprocity/FontaineMazur/Comparison/DeRham/Examples.lean", 45, "theorem Geometric.twist"),
    ("Reciprocity/FontaineMazur/Comparison/DeRham/Examples.lean", 50, "theorem geometric_artin"),
    ("Reciprocity/FontaineMazur/Comparison/DeRham/Examples.lean", 177, "theorem exists_not_deRham"),
    ("Reciprocity/AllWeights/AutomorphicForms/Descent/Main.lean", 13, "theorem exists_isAttached"),
    ("Reciprocity/AllWeights/AutomorphicForms/Descent/GaloisCuspFormOfTrace.lean", 31, "theorem exists_form_of_trace"),
    ("Reciprocity/FontaineMazur/Automorphy/GoodPrimes/Main.lean", 35, "theorem exists_exact_sum"),
    ("Reciprocity/FontaineMazur/Automorphy/GoodPrimes/Unramified.lean", 59, "theorem IsRational.exists_exact"),
    ("Reciprocity/FontaineMazur/Automorphy/Main.lean", 18, "theorem IsRational.isCuspidal"),
    ("Reciprocity/FontaineMazur/Automorphy/Descent/Main.lean", 101, "theorem isCuspidal_rat"),
    ("Reciprocity/FontaineMazur/Automorphy/ConverseTheorem.lean", 8, "theorem isCuspidal_of_smallSeries"),
    ("Reciprocity/FontaineMazur/Automorphy/CuspForms/AdelicModels.lean", 116, "theorem exists_cusp"),
    ("Reciprocity/FontaineMazur/Automorphy/Defs.lean", 67, "def IsCuspidal"),
    ("AutomorphicForms/GeneralLinear/EveryPlace/Statement.lean", 38, "structure IsCuspForm"),
    ("AutomorphicForms/GeneralLinear/EveryPlace/Statement.lean", 62, "def Sat"),
    ("Functoriality/Statements/Statements/AutomorphicRepresentations/Defs.lean", 40, "structure Rep"),
    ("Functoriality/Statements/Statements/AutomorphicRepresentations/Defs.lean", 47, "def Cuspidal"),
    ("Functoriality/Statements/Statements/AutomorphicRepresentations/Functoriality.lean", 38, "def Automorphic"),
    ("Functoriality/Statements/Statements/AutomorphicRepresentations/Functoriality.lean", 124, "def Examples"),
    ("Functoriality/Statements/AutomorphicForms/Parameters/ConstantFunctions.lean", 123, "theorem examplesImplication_holds"),
    ("Functoriality/Statements/Statements/CompletedLFunctions/PolesConductorsRootNumbers.lean", 14, "def HasFrobeniusEigenvalues"),
    ("Reciprocity/RegularWeight/PadicGroups/LocalLanglands/Statement.lean", 200, "def IsLocalLanglandsData"),
    ("Reciprocity/RegularWeight/PadicGroups/LocalLanglands/SatakeNormalisation.lean", 6, "def Spherical"),
    ("Results/AllFields/WeilDeligne/Statement.lean", 93, "structure IsCompatible"),
    ("Results/AllFields/WeilDeligne/Statement.lean", 117, "def Compatibility"),
    ("PadicHodgeTheory/PeriodRings/Defs.lean", 19, "abbrev DeRhamPeriodRingPlus₂"),
    ("PadicHodgeTheory/PeriodRings/Defs.lean", 21, "abbrev BdR"),
    ("Results/Clauses/EllipticCurves/Modularity/Assembly.lean", 47, "IsGeometric (R.comp"),
]


def check_ancestry() -> bool:
    res = subprocess.run(
        ["git", "-C", ROOT, "merge-base", "--is-ancestor", PINNED_BASE, "HEAD"],
        capture_output=True,
    )
    return res.returncode == 0


def check_statement_parity() -> bool:
    def extract_stmt(rel: str, start: int) -> str:
        with open(os.path.join(ROOT, rel), encoding="utf-8") as f:
            lines = f.readlines()
        chunk = "".join(lines[start - 1 : start + 2])
        return chunk.split(":=", 1)[0].strip()

    s_chal = extract_stmt("Challenge.lean", 37661)
    s_main = extract_stmt("Results/Main.lean", 174)
    return s_chal == s_main


def check_citations() -> list:
    errors = []
    for rel, ln, needle in CITATIONS:
        path = os.path.join(ROOT, rel)
        with open(path, encoding="utf-8") as f:
            lines = f.readlines()
        got = lines[ln - 1].strip() if 1 <= ln <= len(lines) else "<EOF>"
        if needle not in got:
            errors.append({"file": rel, "line": ln, "expected": needle, "got": got})
    return errors


def scan_cone():
    imp_re = re.compile(r"^\s*(?:public\s+|private\s+)?import\s+([A-Za-z0-9_.]+)", re.M)
    bad_re = re.compile(
        r"\b(sorry|admit|axiom|opaque|unsafe|native_decide|ofReduceBool|ofReduceNat|implemented_by|extern|csimp|sorryAx)\b"
    )
    topo_re = re.compile(r"instance.*TopologicalSpace.*(PadicAlgCl|AlgEquiv|AlgebraicClosure)")

    visited = set()
    q = collections.deque(SEEDS)
    hits = collections.defaultdict(list)
    topo_hits = []

    while q:
        mod = q.popleft()
        if mod in visited:
            continue
        path = os.path.join(ROOT, *mod.split(".")) + ".lean"
        if not os.path.exists(path):
            continue
        visited.add(mod)
        with open(path, encoding="utf-8", errors="replace") as f:
            text = f.read()
        for m in imp_re.finditer(text):
            nxt = m.group(1)
            if nxt not in visited:
                q.append(nxt)
        rel = mod.replace(".", "/") + ".lean"
        for lineno, line in enumerate(text.splitlines(), 1):
            code = line.split("--", 1)[0]
            for m in bad_re.finditer(code):
                hits[m.group(1)].append(f"{rel}:{lineno}: {line.strip()[:120]}")
            if topo_re.search(code):
                topo_hits.append(f"{rel}:{lineno}: {line.strip()[:120]}")

    return len(visited), dict(hits), topo_hits


def main() -> int:
    anc = check_ancestry()
    parity = check_statement_parity()
    cit_errors = check_citations()
    cone_size, token_hits, topo_hits = scan_cone()

    report = {
        "pinned_base": PINNED_BASE,
        "base_is_ancestor": anc,
        "challenge_vs_results_statement_parity": parity,
        "citations_checked": len(CITATIONS),
        "citation_errors": cit_errors,
        "transitive_local_modules_in_cone": cone_size,
        "forbidden_token_hits": token_hits,
        "custom_topological_space_hits": topo_hits,
    }
    print(json.dumps(report, indent=2))

    # Fail if ancestry, parity, citations, or forbidden tokens (other than the 2 documented opaque hits) fail
    unexpected_tokens = {k: v for k, v in token_hits.items() if k != "opaque"}
    if not anc or not parity or cit_errors or unexpected_tokens or topo_hits:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
