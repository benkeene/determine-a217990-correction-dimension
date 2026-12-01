# Correspondence: informal statements ↔ formal statements

Status: TODO (author). One paragraph: what is proved, at which commit, which checks have run (each one is a
row of "Build and audit record" below). Nothing in this file may describe a build, count or check except by
quoting the command and its output.

## 1. Informal statements and status

TODO: each informal statement (labelled as in `docs/PROOF.md`), with its lab status.

## 2. Statements of record

The statements of record are listed, in order, in `records.yaml`; `Challenge.lean` (record section),
`comparator.json` and `formalization.yaml` are rendered from it by `conductor package render`, and
`conductor package check` compares their record names, order, docstrings and theorem signatures and
fails when they differ. It checks that these files agree with each other, nothing more.

TODO: for each entry of `records.yaml`, in that order, the informal statement (its `informal_ref`), the Lean
statement in words, and the development lemma it is proved from. Do not restate the list itself here: name the
entries, and let `records.yaml` carry the order.

## 3. Definition audit

TODO: each definition in `Challenge.lean`, what it means, and why it is the intended notion.

## 4. Hypotheses and conventions

TODO: natural subtraction, indexing, coercions, universes, and every hypothesis of each statement.

## 5. Formalized scope and gaps

TODO: what is formalized, what is informal only, and exclusions.

## 6. Toolchain

`lean-toolchain`: `leanprover/lean4:v4.35.0-rc3`; Mathlib `v4.35.0-rc3`. Never commit `.lake`.

## 7. Provenance

Per declaration of record: the model that wrote its proof, the job id and the round. Filled by
`conductor package provenance . --from <run.json>`; edit the run, not this table.

<!-- conductor:provenance:begin -->
| declaration | model | job id | round |
|---|---|---|---|
<!-- conductor:provenance:end -->

## 8. Build and audit record

Every row names a command that was run, the commit it ran on, and what came back. The output cell of a
command that ran starts with its exit code. The rest of the cell is one of three things, and the cell shows which:

- lines copied verbatim from the command's output (the decisive lines, not the whole output), followed by the
  quote file they were copied from;
- in square brackets, a description of an output too large to quote: its size, its sha256 and where it was kept;
- for a row whose command cell reads "(no command: the judge's verdict file)", a summary of fields of the
  verdict file that conductor's judge wrote for that round after it ran the commands of the rows at the same
  commit. That cell is a summary of a JSON file, not a quotation, and the row is not a command.

No row describes an outcome that is not in the output or file it names; a check that was not run is a row with
outcome `NOT RUN`.

The table holds the rows of the latest judged commit; rows for earlier commits are in this file's git history.
The commit of a row is the commit the check ran on; a later commit that changes no Lean source, lakefile,
toolchain or manifest has the same Lean inputs. The rows record what was run on the machine that produced this
repository; they are a record, not a recipe. `<judge-dir>` stands for the judge's working directory on that
machine, and the quote files named with their sha256 were kept there; neither is part of this repository. To
check the repository yourself, run `lake build` and the comparator configuration `comparator.json` at the commit
you have.

| date | command | commit | output |
|---|---|---|---|

## 9. Independent statement reconstruction

TODO: the reconstruction transcript, and the Lean check of its equivalence with the statements of record.

## 10. Source provenance

Generated from the conductor template; Palomar scripts in `scripts/` (see `scripts/README.md`).
