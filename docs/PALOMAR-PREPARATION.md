# Palomar preparation

This repository is prepared for two Palomar entries. Nothing has been submitted or registered.

| | Entry 1 | Entry 2 |
|---|---|---|
| Title | Busemann functions for directed distances in the uniform infinite bipolar-oriented triangulation | Directed distances in finite bipolar-oriented triangulations |
| Theorems (arXiv:2510.26123v2) | 1.4, 1.6, 1.7, 1.8 | 1.11, 1.12, 1.13 |
| Comparator configuration | `comparator.json` | `palomar/finite-maps/comparator.json` |
| Metadata | `formalization.yaml` | `palomar/finite-maps/formalization.yaml` |
| Challenge and Solution | `Challenge`, `Solution` | `ChallengeFinite`, `SolutionFinite` |

A submission must give both the configuration path and the metadata path of its entry.

## How the files fit together

- A Challenge imports only Mathlib. It contains the definitions needed to state the theorems, with a docstring on each, and the theorems themselves with `sorry` in place of the proofs.
- The definitions in the namespace `DirectedDistances` are copies of the library's, with the same names. In entry 1, the definitions in the namespace `DLQG1.Palomar.Model` are the short forms used by the Challenge for the whole-plane map, the future map and the limit processes. The modules in `Palomar/Support` contain the same definitions and prove that they agree with the library.
- A Solution proves the theorems from the library.
- Each configuration lists the theorems of the paper first, then the other facts left as `sorry` in the Challenge. These facts show that the definitions make sense, for example that a relation is an equivalence relation or that a distance satisfies the triangle inequality.

The statements of the seven theorems are those of the earlier separate configurations. Theorem 1.6 is now written with the abbreviations `identifiedLDPWitness` and `identifiedSDPWitness`, which stand for the same conditions. A few definitions are written more briefly than before; the support modules prove that they agree with the library.

## Pinned requirements

- [Submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/c5f30d384cf361d671d8379d7c3a06fafd10d806/CONTRIBUTING.md): `c5f30d384cf361d671d8379d7c3a06fafd10d806`.
- [Verification pipeline](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61): `44e9b92236abf993fa0e97c7d01046bd661a8d61`.
- [Metadata format](https://github.com/mathlib-initiative/formalization.yaml/tree/99c678e569c7c4c0772db297c5ddd5e4c9b6322e): v0.4 at `99c678e569c7c4c0772db297c5ddd5e4c9b6322e`.
- [Submission guide](https://palomar-registry.org/how-to-submit) and [agent protocol](https://submit.palomar-registry.org/llms.txt).

The limits for a Challenge are 1,000 lines and 100 KiB. Every Lean file needs a `module` header and at most 10,000 lines. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. Palomar renders each Challenge as a page of at most 8 MiB. Lean `v4.36.0-rc2` is accepted but is not on Palomar's list of versions with guaranteed rendering, and the preflight does not test rendering.

## Checks

```bash
bash scripts/verify-palomar.sh
```

This runs the repository checks and, for each entry, the sandboxed Comparator with NanoDa and an axiom probe. It needs `bubblewrap`. The manual workflow `.github/workflows/comparator.yml` runs Palomar's official preflight for one entry on the commit it is started from. A preflight result holds only for that commit.

## Earlier setup

Until commit `db29e4c9a0e4600f9f1e62a9523692e4c5dba40d` the repository had ten configurations, one for each of the seven theorems above, one each for Propositions 5.9 and 5.16, and one for Lemmas A.1 to A.6. All ten passed the official preflight on that commit on 22 December 2026. Their files and check records are in the history up to that commit. The library still contains the proofs of all these results.
