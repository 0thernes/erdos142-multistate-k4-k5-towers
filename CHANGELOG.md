# Changelog

## Unreleased

- Align the citation and package version fields with the published archival tag and pin its exact source revision. The [release evidence](RELEASE_EVIDENCE.md) separates subsequent edits from the old deposit.
- Add a complete tracked-file check and enforce live Lean dependency reports in the existing workflow. Preserve the proof and manuscript bytes.

## [1.0.1] - 2026-12-16

- The [GitHub archival release](https://github.com/0thernes/erdos142-multistate-k4-k5-towers/releases/tag/v1.0.1) points to [0fb5260e59](https://github.com/0thernes/erdos142-multistate-k4-k5-towers/tree/0fb5260e59e8666c365df1d2e7c1bd8e813eceac). This entry records its publication date in UTC.

## [1.0.0] - 2026-12-15
### Added
- Complete zero-Mathlib Lean 4.35.0 formalization (`MultistateTowers`) resolving Anomalies #09, #20, #35, and #36 (High-Strangeness Frontier of Erdős Problem #142).
- Multi-kernel verification (`lean`, `leanchecker --fresh`, `leanexport` + `nanoda_bin` Rust kernel) and live negative tamper test.
- Independent non-Lean verification oracle (`python3 scripts/verify_multistate_towers.py`).
- Publication-grade AMS-LaTeX preprint (`paper/main.tex`), frozen PDF (`dist/Donahue_2026_Multistate_K4_K6_Bregman_Corners.pdf`), and clean arXiv tarball (`dist/arxiv_submission.tar.gz`).
- Palomar v0.4 bundle (`lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`) and Build Standard v1.2.0 metadata.
