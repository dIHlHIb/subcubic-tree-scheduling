# A sharp density threshold for periodic matching schedules on subcubic trees

In [Polyamorous Scheduling](https://arxiv.org/abs/2403.00465), each edge of a graph has a period f. Every day one chooses a set of edges sharing no vertex, and each edge must be chosen at least once in every f consecutive days. On a tree, the *poly density* is the largest sum of 1/f over the edges at a vertex.

**For trees of maximum degree at most three, the smallest poly density without a schedule is exactly 5/6.** Strictly below 5/6, every such finite tree has a schedule repeating every 12 days. At 5/6, a 28-vertex tree fails even over the first 36 days.

**dIHlHIb** · [Paper](paper.pdf) · [TeX](paper.tex) · [Verification notes](STATUS.md)

**Prior work.** Gąsieniec, Smith and Wild [introduced the problem and poly density](https://arxiv.org/abs/2403.00465). [Biktairov et al., Question 6.1](https://arxiv.org/pdf/2411.06292#page=29) ask if density at most 5/6 suffices for general graphs. [Mack answered no on 12 October 2026](https://github.com/GabeeeM/poly-density-5-6) ([archive](https://doi.org/10.5281/zenodo.23309437)), with a Lean proof. Mack's example, a triangle with two pendant edges, has maximum degree three and density $3/4+1/X$ for arbitrary positive integer $X$. For [stars, Kawamura's pinwheel theorem](https://arxiv.org/abs/2606.27104) gives feasibility even at 5/6. The contribution here is the sharp result for **subcubic trees**, including branching away from the center.

**Proof scope.** [Lean](lean/PolyDensity/Main.lean) proves both halves and the density identity over any ordered field. The paper's reduction to a two-sided schedule and its comparison with fractional covers are outside the formal proof. Lean works directly with a finite prefix.

AI systems wrote the proofs, code and text. Independent AI reviews re-derived the arguments. No human expert or journal has reviewed this work. The literature search cannot establish priority.

## Daily rule

On each day starting at zero, choose a matching in a finite simple undirected graph. Each edge with positive integer period $f$ must occur in every window of $f$ consecutive days. Extra occurrences are allowed. A 12-day schedule satisfies $S(t+12)=S(t)$, with no claim that 12 is its smallest period.

## How the obstruction works

Take a center with a period-6 leaf edge and two arms. An arm consists of a 3-edge followed by a 2-edge, ending in two leaf edges of periods 4 and 12. Merge one period-4 leaf from each of three copies. An infinite schedule would yield a repeatable segment by recurrence of a finite state. In that cyclic schedule the two period-12 edges of each branch must alternate six days apart. At the merged vertex each branch then requires a rotation of the residues 2, 5, 7, 10 modulo 12. Three such rotations cannot be disjoint.

Here is one branch. Parentheses give vertex numbers used by the checker and edge labels are periods. The other copies add 9 and 18 to all nonzero vertex numbers.

```text
 (5)             (2)             (9)
  |               |               |
 12               6              12
  |               |               |
 (4)--2--(3)--3--(1)--3--(6)--2--(7)
  |                               |
  4                               4
  |                               |
 (0)                             (8)
```

For the positive result, a table of 17 patterns has a local extension property. At a vertex of load strictly below 5/6, prescribe any allowed pattern on the incoming edge and the other two edges can be assigned without conflicts. Rooting the tree at a leaf turns this into a schedule.

## Reproduce

From the package directory run

```sh
sh check.sh
```

Use a POSIX shell, Python 3.9 or later and [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) on the path. The checks run offline with standard libraries only. For the proof alone run `sh lean/build.sh`. Set `LEAN` to the absolute path of the executable if needed. The proof script checks the version, compiles into a fresh temporary directory one module at a time and checks the printed dependencies against `propext`, `Classical.choice` and `Quot.sound`.

The checker reconstructs the graph, certifies density by ten matchings of weight 1/12 and a lower bound from the incident periods at one vertex, and enumerates all possible histories on the outlet edge of one branch in days 12–23 of a 36-day schedule. It finds 12 masks and no compatible triple. It also checks all 7,501 ordered local extensions. The search uses the daily constraints directly, independently of the forced-residue proof. The induction from local coverage to arbitrary finite trees is in the paper and in the Lean proof.

A separate [audit.py](audit.py) relaxes the endpoints and enumerates 195,116 center words on days 1 through 34. Only 16 survive both fork tests, and periodic witnesses realize all 12 traces. It independently checks the extension table and searches 12,520 small assignments of periods below the threshold on tree shapes through five vertices.

## Reading the proof

- Read the definitions in [Defs.lean](lean/PolyDensity/Defs.lean) and the statements in [Main.lean](lean/PolyDensity/Main.lean). The list of the 27 edges is at the top of [Junction.lean](lean/PolyDensity/Junction.lean).
- `sharp_threshold` is the theorem of the paper. `question_answer` recovers the already known negative answer to Question 6.1. `tree_density` says that the poly density of a tree is the largest sum of 1/f over the edges at a vertex. `tree_density_exists` establishes attainment and `schedule_from_loads` takes just local load bounds in place of a density witness.
- Lean's core library has no real numbers. The statements are proved for weights in every ordered field, and the axioms are listed in the file. That the reals are an ordered field is standard and not proved here. For the rationals it is proved.
- `junction_not_36` in [Junction.lean](lean/PolyDensity/Junction.lean) says that already the first 36 days cannot be scheduled.
- The programs and their counts are not part of the Lean proof.

## Limits

The sharp positive result concerns finite subcubic trees. The example rules out an inclusive test at 5/6 for trees. Graphs with cycles can be infeasible below 5/6, as the earlier example shows. The thresholds for general graphs and for general trees are left undetermined. There is no minimality claim for the vertex count or schedule period.

Code, proofs in Lean and test data are under MIT. The paper and other prose are under CC BY 4.0. See [LICENSE](LICENSE) and [CITATION.cff](CITATION.cff).
