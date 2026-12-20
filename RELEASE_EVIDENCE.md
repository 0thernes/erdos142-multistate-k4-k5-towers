# Multistate constructions for arithmetic progressions and a second variation identity

## How to cite this software

The latest archival tag reviewed here is [v1.0.1](https://github.com/0thernes/erdos142-multistate-k4-k5-towers/releases/tag/v1.0.1) from 2026-12-16 UTC. Its Git commit is [0fb5260e59e8666c365df1d2e7c1bd8e813eceac](https://github.com/0thernes/erdos142-multistate-k4-k5-towers/tree/0fb5260e59e8666c365df1d2e7c1bd8e813eceac). The citation refers to that edition. For subsequent changes record the actual commit as well. The working tree contains unreleased corrections. No published tag or DOI was replaced.

The [previous main revision](https://github.com/0thernes/erdos142-multistate-k4-k5-towers/tree/e556c0861c71eecf6530ff620d51522e3f2bf954) carried version 1.0.0 in VERSION, 1.0.0 in the citation, 1.0.1 in the Lake package and 1.0.1 in the Zenodo template. The version fields here follow the GitHub release label. This convention does not change older ZIP contents. A future release requires a new version, date and matching source reference.

The former template linked [a Software Heritage snapshot](https://archive.softwareheritage.org/swh:1:snp:a97bc9b2e6aba7b072152ca64b001df5a8de2701). A snapshot records repository references at a point in time. Check its branch or tag target against the desired revision before citing it. It cannot serve as a permanent identity for every future release. The timestamp response and older verification receipt apply only to their original inputs. No current timestamp or new independent kernel attestation is claimed.

## Mathematical scope

The five comparator targets concern a second variation, affine and quadratic cost identities, a projection and a comparison with 3/5. A comparison within this family cannot establish global optimality. This AI-assisted research software accompanies an unrefereed study. The original paper and supplementary material are retained as historical documents. Earlier priority descriptions and declaration names carry no additional proof content. The software supplies no resolution of Erdős problem 142.

The [core report list](MultistateTowers/VerifyAxioms.lean) names 14 declarations. The [comparator](Solution.lean) supplies the following 5 targets.

- `MultistateTowers.Palomar.target_odd_group_bregman_zero_hessian`
- `MultistateTowers.Palomar.target_k4_affine_cost_vanishes`
- `MultistateTowers.Palomar.target_k4_quadratic_energy`
- `MultistateTowers.Palomar.target_corners_to_3ap_projection`
- `MultistateTowers.Palomar.target_k6_four_band_beats_three_fifths`

The live check rejects missing, extra, repeated or reordered reports, unexpected output and dependencies outside propext, Classical.choice and Quot.sound in the core. For the comparator targets it enforces the stricter two-axiom list in comparator.json. Only propext and Quot.sound are allowed there. Statement templates can contain deliberate proof placeholders. They are excluded from the solution checks. These checks test declared dependencies. They do not establish external comparator acceptance, novelty, or the validity of hypotheses beyond the formal statements.

## Rebuild

Use Git, Python 3.11 or later and the [Lean toolchain](lean-toolchain). Start in a clean LF checkout. The checksum check compares the entire Git inventory against CHECKSUMS.sha256 and excludes only the manifest itself. A checksum establishes byte agreement only if the reference is trusted.

~~~sh
git rev-parse HEAD
python3 -B -O scripts/check_evidence.py
lake build
lake env lean -DwarningAsError=true MultistateTowers/VerifyAxioms.lean
lake env lean -DwarningAsError=true Solution.lean
python3 -B -O scripts/check_evidence.py --lean
lake env leanchecker --fresh MultistateTowers
~~~

See the [workflow](.github/workflows/verify.yml) for additional project-specific commands. The local checker also accepts a proposed tag via --tag. Before tagging a new version, review the citation revision and date independently.
