# Statement and proof scope

The root solution proves a quadratic cancellation under the OddReflection laws and a zero-sum condition, two identities for four terms, the corner projection identity, and two integer inequalities involving 11/18. The last target compares constants. It gives no global optimality theorem for multiband constructions.

## Root solution

The [isolated template](Challenge.lean) and [implementation](Solution.lean) are named by [comparator.json](comparator.json). The checked root declarations are

- `MultistateTowers.Palomar.target_odd_group_bregman_zero_hessian`
- `MultistateTowers.Palomar.target_k4_affine_cost_vanishes`
- `MultistateTowers.Palomar.target_k4_quadratic_energy`
- `MultistateTowers.Palomar.target_corners_to_3ap_projection`
- `MultistateTowers.Palomar.target_k6_four_band_beats_three_fifths`

## Other evidence

The [auxiliary template](lean/Challenge.lean) and [auxiliary solution](lean/Solution.lean) have their own statements. Library results can be reused in both suites, so adding those counts would double-count evidence. The two templates deliberately have proof holes. Claims about completed proofs apply to the solution and its dependencies.

The [release checks](RELEASE_EVIDENCE.md) describe the dependency reports for this edition. The [checker](scripts/check_evidence.py) reads the configured root targets. This audit cannot certify external comparator acceptance, mathematical priority, or every claim in a paper. [Earlier statement commentary](https://github.com/0thernes/erdos142-multistate-k4-k5-towers/tree/e556c0861c71eecf6530ff620d51522e3f2bf954/STATEMENT_FIDELITY.md) remains available at its original revision.
