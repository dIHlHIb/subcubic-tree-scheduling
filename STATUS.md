# Verification notes

## What the proof checks

[Definitions](lean/PolyDensity/Defs.lean) · [Theorem](lean/PolyDensity/Main.lean) · [Obstruction](lean/PolyDensity/Junction.lean)

* The finite graph is simple and undirected. A tree is nonempty and has a unique simple path between any two vertices. Feasibility covers every window starting at any nonnegative day. `recurrence_le_iff` relates this to the recurrence convention.
* Density uses nonnegative edge weights totaling one, maximizing the reciprocal of the best score over maximal matchings. Each edge contributes once. The edgeless convention is zero. `tree_density` gives the equivalence with maximum incident load and `tree_density_exists` proves attainment. The ordered-field interface has a rational instance. The standard instance on the reals is outside this development.
* `sharp_threshold`, `least_infeasible_density` and `schedule_from_loads` cover the two claims and the local test. `junction_edges` checks the 27 edges and periods, and `junction_not_36` excludes any feasible 36-day prefix. `table_eq_rotations` connects the printed lists to the formal table.
* The two-sided extension in the paper and the discussion of linear programming duality are paper arguments. `question_answer` is a consequence already known from [Mack's example](https://github.com/GabeeeM/poly-density-5-6).

## Finite checks

The branch and center searches both give twelve traces and no disjoint triple. The table passes 7,501 ordered extension checks. These counts describe the programs. The formal proof checks the extension property directly.

## Checks and limits

`sh check.sh` runs the finite checks and compiles every module with Lean 4.19.0 and its core library. The combined dependencies of the audited results are `propext`, `Classical.choice` and `Quot.sound`. The programs and the account of prior work are outside the formal proof.

AI systems wrote the text, proofs and programs. Independent AI reviews re-derived the arguments and checked finite cases. No human expert or journal has reviewed this work. Priority remains unconfirmed. The searches included preprints, citing papers, blogs and public proof repositories, with incomplete coverage of full texts and recent uploads.

One possibly related source could not be opened while searching: B. Smith's 2025 PhD thesis (University of Liverpool) on periodic scheduling and polycules. If it already contains the tree result, please open an issue.
