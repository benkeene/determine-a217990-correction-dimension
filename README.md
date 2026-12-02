# determine-a217990-correction-dimension

Determine A217990(20), with a correction at dimension 19 — a Lean 4 / Mathlib formalization.

For Boolean matrices with OR-AND multiplication let a(n) be the maximum, over all A in {0,1}^{n×n}, of the number |{A^t : t ≥ 1}| of distinct positive powers of A (OEIS A217990). The records state a(19) = 454 and a(20) = 455, each as a universal upper bound over all n × n Boolean matrices together with the explicit matrix of the proof of record (D_19, respectively D_20) attaining it.

Statements of record (4): `DetermineA217990CorrectionDimension.num_powers_le_454_of_dim_19`, `DetermineA217990CorrectionDimension.num_powers_d19_eq_454`, `DetermineA217990CorrectionDimension.num_powers_le_455_of_dim_20`, `DetermineA217990CorrectionDimension.num_powers_d20_eq_455`. They are stated in `Challenge.lean` and proved in `Solution.lean`; `CORRESPONDENCE.md` maps them to the informal proof.

`CORRESPONDENCE.md` §8 records the commands, commits, outputs and judge's verdict supporting the status summarized below.

## Layout

- `Challenge.lean` — statements of record (Mathlib-only imports, deliberate `sorry`s). The record section is
  rendered from `records.yaml`.
- `Solution.lean` — restates and proves each statement of record; does not import `Challenge`. The definitions
  are restated in `DetermineA217990CorrectionDimension/Basic.lean`.
- `DetermineA217990CorrectionDimension/` — the development library.
- `records.yaml` — the ordered list of statements of record; `comparator.json` and `formalization.yaml`
  (`status.main_results`, `alignment.statements`) are rendered from it.
- `docs/PROOF.md` — the informal proof; `CORRESPONDENCE.md` — informal ↔ formal correspondence and the audit
  record.

## Building and checking

```
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh          # Linux with bubblewrap; configured as the CI job "Check statement against solution"; no run is recorded
conductor package check .               # records.yaml ↔ Challenge.lean ↔ comparator.json ↔ formalization.yaml ↔ Solution.lean
```

Pinned toolchain `leanprover/lean4:v4.35.0-rc3`, Mathlib `v4.35.0-rc3`. Never commit `.lake`.

On a conductor host, set `CANONICAL_LAKE` to the canonical prebuilt `.lake` directory and run `conductor lean lake-clone --from "$CANONICAL_LAKE" --to .` in place of `lake exe cache get`. This clones its `packages` subtree into `.lake/packages`. Run `lake build` for the project modules. CI runs `./scripts/verify-comparator.sh` as described in `scripts/README.md`.

## Who wrote what

Ben Keene designed and ran the pipeline. What a person reviewed, and what no person reviewed, is stated in one
place: the `review` block of `formalization.yaml`. A Claude Opus job drafted the statements of record and their seven definitions (`formalization.yaml`, `tool_setup`). `CORRESPONDENCE.md` §7 identifies the jobs and commits that supplied bodies for the development targets tracked by the run, and gives plan materialization as the source of the four `Solution.lean` bridges; commits keep their `Co-Authored-By`
and `Astra-*` trailers. Agent reviews are advisory and are never treated as evidence. The evidence recorded here is the rows of
`CORRESPONDENCE.md` §8: local Lean builds, axiom sweeps, `leanchecker` runs and the statement-fidelity comparison of `Challenge` with `Solution`. The comparator CI job is configured, but §8 records no run of it (NOT RUN), so no comparator result is claimed. Decisions of scope, promotion and submission are Ben Keene's.

## Palomar entry and citation

Registered as [PALOMAR-2026-12-02-000005](https://palomar-registry.org/entry?id=PALOMAR-2026-12-02-000005), in one
immutable version:

- [version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-02-000005&version=1), registered 2026-12-02 at commit
  `3d579162ceb737bc376058e144ad629c06ec744f`; automated review: "No problems were identified."

Palomar's mechanical verification (https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/46955776008) checked
the four statements of record with Comparator. The preflight of the same commit with the same pipeline
(https://github.com/benkeene/determine-a217990-correction-dimension/actions/runs/46953671651) reports that the Lean
default kernel, nanoda and con-ron accepted the solution, using only `propext`, `Classical.choice` and `Quot.sound`.
The automated review (codex:gpt-6-sol) is not human peer review and not an endorsement.

To cite version 1:

```bibtex
@misc{palomar-2026-12-02-000005-v1,
  author = {Ben Keene},
  title = {{Determine A217990(20), with a correction at dimension 19}},
  year = {2026},
  howpublished = {Palomar, PALOMAR-2026-12-02-000005 v1},
  url = {https://palomar-registry.org/entry?id=PALOMAR-2026-12-02-000005&version=1},
}
```

Commits on main after `3d57916` are not part of version 1.

## OEIS

Pending. An edit to [A217990](https://oeis.org/A217990) was proposed on 2026-12-02 (by Benjamin Keene): it corrects
a(19) from 420 to 454 and adds a(20) = 455. It has not been reviewed or approved by the OEIS editors; until it is,
the published entry lists a(19) = 420 and no a(20). The proposed edit is in the entry's
[history](https://oeis.org/history?seq=A217990).

## Submission

Palomar submissions go through https://submit.palomar-registry.org/ with the full 40-character commit SHA.
Before submitting, run `conductor package checklist .` and complete its items with quoted outputs. Dispatch the `Palomar preflight` workflow for the exact submission commit and wait for its full-mode report to say `status: pass`.

## License

Apache-2.0; see `LICENSE`.
