# determine-a217990-correction-dimension

Determine A217990(20), with a correction at dimension 19 — a Lean 4 / Mathlib formalization.

For Boolean matrices with OR-AND multiplication let a(n) be the maximum, over all A in {0,1}^{n×n}, of the number |{A^t : t ≥ 1}| of distinct positive powers of A (OEIS A217990). The records state a(19) = 454 and a(20) = 455, each as a universal upper bound over all n × n Boolean matrices together with the explicit matrix of the proof of record (D_19, respectively D_20) attaining it.

Statements of record (4): `DetermineA217990CorrectionDimension.num_powers_le_454_of_dim_19`, `DetermineA217990CorrectionDimension.num_powers_d19_eq_454`, `DetermineA217990CorrectionDimension.num_powers_le_455_of_dim_20`, `DetermineA217990CorrectionDimension.num_powers_d20_eq_455`. They are stated in `Challenge.lean` and proved in `Solution.lean`; `CORRESPONDENCE.md` maps them to the informal proof.

Status: this file makes no claim about builds or checks. The commands that were run, the commit each ran on and their outputs are the rows of `CORRESPONDENCE.md` §8 ("Build and audit record").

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

On a conductor host, skip `lake exe cache get`: there `.lake/packages` is a copy-on-write clone of the canonical
prebuilt `.lake` (`conductor lean lake-clone`), and `./scripts/verify-comparator.sh` is left to CI (see
`scripts/README.md`).

## Who wrote what

Ben Keene designed and ran the pipeline. What a person reviewed, and what no person reviewed, is stated in one
place: the `review` block of `formalization.yaml`. The statements of record and definitions were drafted by a Claude Opus job (`formalization.yaml`, `tool_setup`). `CORRESPONDENCE.md` §7
("Provenance") names, per declaration of the development, the model job and commit that supplied its proof, and gives plan materialization as the source of the four `Solution.lean` bridges; commits keep their `Co-Authored-By`
and `Astra-*` trailers. Agent reviews are advisory and are never treated as evidence. The evidence recorded here is the rows of
`CORRESPONDENCE.md` §8: local Lean builds, axiom sweeps, `leanchecker` runs and the statement-fidelity comparison of `Challenge` with `Solution`. The comparator CI job is configured, but §8 records no run of it (NOT RUN), so no comparator result is claimed. Decisions of scope, promotion and submission are Ben Keene's.

## Palomar entry and citation

No Palomar entry, version, registered commit or registry citation is recorded for this repository.

## Submission

Palomar submissions go through https://submit.palomar-registry.org/ with the full 40-character commit SHA.
Before submitting, run `conductor package checklist .` and tick every item with a quoted output.

## License

Apache-2.0; see `LICENSE`.
