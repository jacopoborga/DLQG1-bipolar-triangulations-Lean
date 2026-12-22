# DLQG1: bipolar triangulations in Lean

[![Lean verification](https://github.com/jacopoborga/DLQG1-bipolar-triangulations-Lean/actions/workflows/lean.yml/badge.svg)](https://github.com/jacopoborga/DLQG1-bipolar-triangulations-Lean/actions/workflows/lean.yml)
[![Comparator official preflight](https://github.com/jacopoborga/DLQG1-bipolar-triangulations-Lean/actions/workflows/comparator.yml/badge.svg)](https://github.com/jacopoborga/DLQG1-bipolar-triangulations-Lean/actions/workflows/comparator.yml)

Both workflows are started by hand; a result applies only to the commit it ran on.

A Lean 4 / Mathlib development of **90 numbered definitions, theorems, propositions and lemmas**, including Appendix A, associated with *Directed distances in bipolar-oriented triangulations: exact exponents and scaling limits* by **Jacopo Borga and Ewain Gwynne** ([arXiv:2510.26123v2](https://arxiv.org/abs/2510.26123v2), version 2 of 13 November 2026).

**Paper version.** All statement numbers, labels and correspondence notes refer to **arXiv version 2**. The 90 numbered statements in its TeX source are byte-identical to those against which the Lean statements were reviewed; see [CORRESPONDENCE.md](CORRESPONDENCE.md). Version 1 (30 October 2025) differs in 19 of the 90 statements and in the numbering of three of them.

**Author-approved public release.** The accepted 90-item statements are preserved. The correspondence table uses arXiv version 2 of the paper. Additional source-domain views and supporting proofs account for that version’s boundary conventions; the general implementation interfaces remain available. The precise rendering conventions are recorded below.

## What is included

The library contains the 90 entries, their defining interfaces and proof dependencies: directed distances and geodesics, KMSW constructions and rooted plane-map limits, Busemann functions and stable limits, finite-cell estimates, and the Appendix Tauberian arguments. Required supporting lemmas are included. Supplementary developments and manuscript PDFs, LaTeX files and source archives are excluded.

- [CORRESPONDENCE.md](CORRESPONDENCE.md) maps every current paper label and number to its exact Lean export.
- [ERRATA-AND-DEVIATIONS.md](docs/ERRATA-AND-DEVIATIONS.md) records scope conventions and source-alignment issues.
- [SOURCE-MANIFEST.json](SOURCE-MANIFEST.json) identifies the exact public files and their hashes.
- [PUBLICATION.md](PUBLICATION.md) records author approval and preservation of historical receipts.
- [VERIFICATION.md](VERIFICATION.md) records the isolated build, integrity checks, axiom audit and fresh kernel replay.

The main entry point is `import DirectedDistances`. It reexports `DirectedDistances.DeliveryVerificationRoot`; the source-facing statements are organized under `DirectedDistances/Paper/Section1`, `Section3`, …, `Section7` and `AppendixA`. The full statements and definitions are in the files linked from the correspondence table.

## Scope and faithfulness

The arXiv v2 numbering is **Definition 3.8** for local topology, **Proposition 3.9** for the whole-plane KMSW limit, and **Lemma 3.10** for the infinite-map boundary statement. Public Lean declaration names remain stable. Implementation identifiers such as `D39` retain the arXiv v1 numbering; the correspondence table is authoritative for arXiv v2.

The formalization preserves plane orientation, rotations, incidence, geometric missing edges and the ordered root. Unreachable longest- and shortest-path distances are negative and positive infinity respectively. Simultaneous probability-one statements, equality in law and functional convergence are distinguished.

Definition 3.17 is represented by a source-facing view that combines the general boundary-channeled predicate with simple boundary or the single-edge exception. The supporting proofs identify the right-boundary-one classes and the finite sampling laws used downstream. Definition 1.1’s external-boundary convention has a separate source-domain predicate, with proofs for the finite KMSW maps, the UIQBOT on its existing probability-one event, and the whole-plane limit. These views are in [SourceBoundaryChanneled.lean](verification/SourceBoundaryChanneled.lean), [SourceBoundaryDomain.lean](verification/SourceBoundaryDomain.lean) and [SourceScopeCheck.lean](verification/SourceScopeCheck.lean). They do not identify the broader generic classes with the restricted source classes. Other recorded conventions include extended-supremum longest-path distance, left-limit negative-time reversal, the marked vertex in Lemma 3.12 and the boundary-channeled future in Lemma 5.10.

## Errata and deviations

There are **17 numbered entries with explicit rendering or scope notes**, including **four approved conventions not printed in the paper**. The [deviations record](docs/ERRATA-AND-DEVIATIONS.md) gives counts by source section and distinguishes proved source-domain bindings from previously approved conventions that are not literal in the arXiv v2 text. These notes are part of the correspondence claim.

## Building and verification

The pinned toolchain is **Lean `v4.36.0-rc2`**. Mathlib is pinned to **`9d581dfff2e41de989072ea63abf3daf69311520`**; `lake-manifest.json` fixes all dependency revisions. Install [elan](https://github.com/leanprover/elan), then from the repository root run:

```bash
LEAN_NUM_THREADS=4 bash scripts/verify.sh
```

The script builds pinned dependencies when their compiled cache is unavailable. A verified pinned dependency cache can be reused without changing the manifest. The scripts use Bash and Python’s standard library (Python 3.6 or newer); validation was performed on Linux. `LEAN_NUM_THREADS=4 bash scripts/verify.sh` runs the same checks and stores local logs below `.lake/release-verification/`. When reusing an already verified, metadata-free dependency cache, the supported Lake package override can be supplied as `DLQG_LAKE_PACKAGES=.lake/offline-packages.json scripts/verify.sh`; it does not change the pinned project configuration.

The axiom probes list every advertised wrapper and the required implementation exports. The expected foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. The fresh replay checks the compiled proof terms; correspondence review separately addresses their mathematical interpretation.

## Results compared for Palomar

[Palomar](https://palomar-registry.org/) records machine-checked Lean results. Each entry compares a standalone statement file (the Challenge) with this library’s proofs (the Solution). Ten configurations select **fifteen of the 90 entries**; the other 75 are checked by the build, axiom probes and kernel replay described above, not by a separate Challenge. [VERIFICATION.md](VERIFICATION.md) and the [official receipts](verification/PALOMAR-OFFICIAL-RESULTS.json) record what was run and at which commit.

| Paper result (arXiv v2) | Configuration | Entry metadata | Compared declaration | Notes |
|---|---|---|---|---|
| Theorem 1.4 | [`busemann.json`](palomar/principal/busemann.json) | [`busemann`](palomar/entries/busemann/formalization.yaml) | `DLQG1.Palomar.Principal.busemann` | [coverage](docs/PALOMAR-BUSEMANN.md) |
| Theorem 1.6 | [`busemann-convergence.json`](palomar/principal/busemann-convergence.json) | [`busemann-convergence`](palomar/entries/busemann-convergence/formalization.yaml) | `DLQG1.Palomar.Principal.busemann_convergence` | [coverage](docs/PALOMAR-CONVERGENCE.md) |
| Theorem 1.7 | [`busemann-increments.json`](palomar/principal/busemann-increments.json) | [`busemann-increments`](palomar/entries/busemann-increments/formalization.yaml) | `DLQG1.Palomar.Principal.busemann_increments` | [coverage](docs/PALOMAR-BUSEMANN-PROPERTIES.md) |
| Theorem 1.8 | [`busemann-tails.json`](palomar/principal/busemann-tails.json) | [`busemann-tails`](palomar/entries/busemann-tails/formalization.yaml) | `DLQG1.Palomar.Principal.busemann_tails` | [coverage](docs/PALOMAR-BUSEMANN-PROPERTIES.md) |
| Theorem 1.11 | [`boltzmann-distances.json`](palomar/principal/boltzmann-distances.json) | [`boltzmann-distances`](palomar/entries/boltzmann-distances/formalization.yaml) | `DLQG1.Palomar.Principal.boltzmann_distances` | [coverage](docs/PALOMAR-BOLTZMANN-DISTANCES.md) |
| Theorem 1.12 | [`cell-ldp.json`](palomar/principal/cell-ldp.json) | [`cell-ldp`](palomar/entries/cell-ldp/formalization.yaml) | `DLQG1.Palomar.Principal.cell_ldp` | [coverage](docs/PALOMAR-CELLLDP.md) |
| Theorem 1.13 | [`cell-sdp.json`](palomar/principal/cell-sdp.json) | [`cell-sdp`](palomar/entries/cell-sdp/formalization.yaml) | `DLQG1.Palomar.Principal.cell_sdp` | [coverage](docs/PALOMAR-CELLSDP.md) |
| Proposition 5.9 | [`half-plane-reflection.json`](palomar/principal/half-plane-reflection.json) | [`half-plane-reflection`](palomar/entries/half-plane-reflection/formalization.yaml) | `DLQG1.Palomar.Principal.half_plane_reflection` | [coverage](docs/PALOMAR-HALF-PLANE-REFLECTION.md) |
| Proposition 5.16 | [`disk-local-limit.json`](palomar/principal/disk-local-limit.json) | [`disk-local-limit`](palomar/entries/disk-local-limit/formalization.yaml) | `DLQG1.Palomar.Principal.disk_local_limit` | [coverage](docs/PALOMAR-DISK-LOCAL-LIMIT.md) |
| Lemmas A.1–A.6 | [`comparator.json`](comparator.json) | [`appendix-lemmas`](palomar/entries/appendix-lemmas/formalization.yaml) | six lemmas in `DLQG1.Palomar.AppendixA` | module documentation |

Each configuration has its own `formalization.yaml` with its own title and abstract, in the folder linked under “Entry metadata”. The root [formalization.yaml](formalization.yaml) describes the whole project.

Besides its main result, a configuration may compare auxiliary facts showing that the objects in the statement are well defined. These are not separate results; the coverage notes list them.

### What the results say

The **UIBOT** is the uniform infinite bipolar-oriented triangulation, built by the KMSW procedure from a two-sided walk whose steps are independent and uniform on (1, −1), (−1, 0) and (0, 1). M₀ is the submap explored after time 0, with boundary vertices x_k (k an integer) and root edge from x₀ to x₁. The cell M(0,n) is the submap explored in the first n steps. **LDP** and **SDP** denote the lengths of the longest and shortest directed paths from one vertex to another.

- **Theorem 1.4 (Busemann functions).** Almost surely, for LDP and for SDP, there is exactly one integer-valued function X on the integers with X(0) = 0 and the following property: for any k and k′, and any sequence of distinct vertices w_j reachable from both x_k and x_k′, the difference X(k′) − X(k) equals the distance from x_k′ to w_j minus the distance from x_k to w_j for all large j.
- **Theorem 1.6 (scaling limits).** For LDP, k^(−3/2) X(⌊kt⌋) converges in law, in the local Skorokhod topology on the real line. The limit is minus a 2/3-stable subordinator for t ≥ 0 and an independent symmetric 2/3-stable Lévy process in −t for t < 0. For SDP, k^(−3/4) X(⌊kt⌋) converges to a 4/3-stable Lévy process with only upward jumps for t ≥ 0 and an independent symmetric 4/3-stable Lévy process in −t for t < 0.
- **Theorem 1.7 (increments).** The increments X(k) − X(k−1) are independent. They have one common law for k ≥ 1 and one for k ≤ 0. For k ≥ 1 they are at most −1 for LDP and at least −1 for SDP. For k ≤ 0 their law is symmetric.
- **Theorem 1.8 (tails).** For LDP there is c > 0 such that P(X(1) − X(0) ≤ −x) = c x^(−2/3) + o(x^(−2/3)) and P(|X(0) − X(−1)| ≥ x) = 2c x^(−2/3) + o(x^(−2/3)). For SDP the same holds with exponent −4/3 and the event X(1) − X(0) ≥ x, with another constant; every SDP increment is also integrable with mean zero.
- **Theorem 1.11 (Boltzmann maps).** Take a Boltzmann bipolar-oriented triangulation with right boundary length r and a marked left boundary vertex. For each δ in (0, 1) there is one A > 1 such that, for every r ≥ 1, with probability at least 1 − δ: the source-to-sink LDP is between r^(3/2)/A and A r^(3/2); the source-to-sink SDP is at most A r^(3/4); and some right boundary vertex is at SDP at least r^(3/4)/A from the source.
- **Theorem 1.12 (longest paths in a cell).** For each δ in (0, 1) there is one A > 1 such that, for every n ≥ 1, with probability at least 1 − δ the largest LDP between two vertices of M(0,n) is between n^(3/4)/A and A n^(3/4).
- **Theorem 1.13 (shortest paths in a cell).** For each δ in (0, 1) there is one A > 1 such that, for every n ≥ 1, with probability at least 1 − δ: every lower boundary vertex of M(0,n) has SDP at most A n^(3/8) to some upper boundary vertex; every upper boundary vertex is reached from some lower boundary vertex with SDP at most A n^(3/8); and some lower boundary vertex to the right of the root edge is at SDP at least n^(3/8)/A from x₀.
- **Proposition 5.9 (reflection symmetry).** The uniform infinite boundary-channeled half-plane triangulation (UIBHBOT), with its marked boundary edge, has the same law as its mirror image.
- **Proposition 5.16 (local limit).** Here n ≥ 1 sets the size of the finite map: the map has n − 1 non-boundary edges, and the walk that encodes it has n steps. Let ℓ_n be positive integers with n − ℓ_n in {0, 3, 6, …} and ℓ_n between √n/A and A√n for some A > 1. Choose a map uniformly among the boundary-channeled bipolar-oriented triangulations with ℓ_n + 1 left boundary edges, one right boundary edge and n − 1 non-boundary edges; boundary-channeled means that no non-boundary edge points to a boundary vertex other than the sink. Declare every left boundary edge missing except the one ending at the sink, and mark one of the ℓ_n missing edges uniformly at random. As n → ∞, the marked map converges in law to the UIBHBOT in the local (Benjamini–Schramm) topology.
- **Lemma A.1.** Let ψ be continuous on the closed unit disk and holomorphic inside, with ψ(e^(it)) = 1 + c|t|^ν + o(|t|^ν) as t ↓ 0 and the conjugate coefficient as t ↑ 0, where 0 < ν < 1 and Re c ≠ 0. Then ψ(1 − r) = 1 + b r^ν + o(r^ν) as r ↓ 0, with b = Re(c)/cos(πν/2) ≠ 0.
- **Lemma A.2.** If the generating function of a nonnegative integer-valued X has such an expansion on the unit circle, then Re c < 0 and P(X > R) = a R^(−ν) + o(R^(−ν)), with a = −Re(c)/(Γ(1−ν) cos(πν/2)) > 0.
- **Lemma A.3.** If the expansion is instead 1 + i c₁ t + c₂|t|^(1+ν) + o(|t|^(1+ν)) as t ↓ 0, with the conjugate of c₂ as t ↑ 0, c₁ > 0 and c₂ not real, then Im c₂ < 0 and P(X > R) = a R^(−1−ν) + o(R^(−1−ν)), with a = −ν Im(c₂)/(Γ(1−ν) cos(πν/2)) > 0.
- **Lemma A.4.** If f ≥ 0 on the nonnegative integers has tail sums S(k) = c′k^(−ν) + o(k^(−ν)) with c′ > 0 and 0 < ν < 1, then the sine series Σ f(k) sin(tk) is positive for all small t > 0.
- **Lemma A.5.** That sine series equals its summation by parts, Σ S(k+1)(sin((k+1)t) − sin(kt)), and the improper integral of S(⌊u/t⌋+1) cos u over u ≥ 0, for every t > 0.
- **Lemma A.6.** For 0 < ν < 1, the improper integral of (⌊u/t⌋+1)^(−ν) cos u over u ≥ 0 equals Γ(1−ν) sin(πν/2) t^ν + o(t^ν) as t ↓ 0; its difference from t^ν times the integral of u^(−ν) cos u is O(t).

**Conventions that differ from the printed text.** Longest-path distance is an extended supremum, so it is +∞ if path lengths are unbounded (Definition 1.2). Theorem 1.4 states one probability-one event for all k, k′ and all sequences. In Theorem 1.6 the negative side of the limit is read through left limits, X((−t)−), so that the whole path is right-continuous. The [deviations record](docs/ERRATA-AND-DEVIATIONS.md) covers all 90 entries.

**Origin and sources.** All statements and their mathematical proofs come from the paper; the Lean proofs were written for this project. No novelty beyond the paper is claimed. No search for earlier formalizations of these results is recorded in this repository.

`bash scripts/verify-palomar.sh` reruns all ten configurations and one overlapping pilot (Lemma A.2 alone). The [preparation record](docs/PALOMAR-PREPARATION.md) gives the pinned policy and pipeline revisions.

## How this was built

AI coding agents produced the Lean development under **Jacopo Borga’s supervision**. Human decisions covered mathematical interpretation and corrections; Lean checked the formal proof terms. Separate agent reviews examined source correspondence and release integrity. This is distinct from external human peer review.

Development used OpenAI Codex models in the Sol, Luna and Astra families and Anthropic Claude models. The v0.1.0 public-release preparation and independent reviews used Sol. The Palomar preparation used Sol and Luna for implementation and bounded Astra review of the final Proposition 5.16 scope; Astra did not implement its proof. Tools, review scope and the limits of available cost information are recorded in [formalization.yaml](formalization.yaml). Total subscription and infrastructure spending was not separately tracked for this export.

## Credits and citation

The mathematical paper is by **Jacopo Borga and Ewain Gwynne**. The formalization was directed by **Jacopo Borga**. The project builds on Lean 4, Mathlib, Lake and elan. The release checklist and documentation structure follow Scott Armstrong’s `lean-public-release` workflow and [HighContrastHomogenization](https://github.com/scottnarmstrong/HighContrastHomogenization).

Please cite the software using [CITATION.cff](CITATION.cff), together with the paper. Paper authorship and formalization participation are recorded separately; no additional coauthor review is inferred.

## License

The Lean code and release documentation are offered under **Apache-2.0**, in [LICENSE](LICENSE). Third-party dependency licenses and retained source notices remain applicable. The manuscript is not distributed or licensed by this repository.
