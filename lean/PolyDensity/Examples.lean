import PolyDensity.Main
import PolyDensity.Rational
/-!
# Checks of the statements

The hypotheses can be satisfied, the threshold cannot be moved, and the window condition of `Feasible`
is the bound on the recurrence time used in the literature.
-/
namespace PolyDensity
open OrderedField

/-- One edge of period 2. -/
def oneEdge : Instance 2 where
  adj u v := u != v
  adj_symm := by decide
  adj_irrefl := by decide
  period _ _ := 2
  period_symm _ _ := rfl
  period_pos _ _ _ := by decide

/-- The hypotheses of `schedulable_below` hold for one edge of period 2, with density 1/2. -/
theorem oneEdge_example : oneEdge.IsTree ∧ (∀ v, oneEdge.degree v ≤ 3) ∧
    oneEdge.IsPolyDensity (num 1 / num 2 : Rational) ∧
    (num 1 / num 2 : Rational) < num 5 / num 6 := by
  have t : oneEdge.IsTree := Instance.isTree_of_parent (par := fun _ => 0) (dep := fun v => v.val)
    (by decide) ⟨by decide, by decide, by decide⟩
  have m : oneEdge.Multiple 2 := ⟨by decide, by decide⟩
  have l : ∀ v, oneEdge.natLoad 2 v = 1 := by decide
  have h2 : (num 2 : Rational) ≠ 0 := num_ne (by decide)
  have e : ∀ v, oneEdge.load v = (num 1 / num 2 : Rational) := by
    intro v
    refine mul_right_cancel h2 ?_
    rw [div_mul _ _ h2, mul_comm, ← Instance.num_natLoad m, l v]
  refine ⟨t, by decide, (t.density_iff _).2 ⟨fun v => le_of_eq (e v), 0, e 0⟩, ?_⟩
  intro h
  have h := mul_le_mul_right (num_nonneg 6) h
  rw [div_mul _ _ (num_ne (by decide)), show 6 = 2 * 3 from rfl, num_mul, ← mul_assoc,
    div_mul _ _ h2, ← num_mul] at h
  exact num_lt (by decide) h

/-- The strict inequality in `schedulable_below` cannot be replaced by `≤`, even if the schedule
need not be periodic. -/
theorem not_at_threshold (K : Type) [OrderedField K] :
    ¬ ∀ (n : Nat) (G : Instance n) (d : K), G.IsTree → (∀ v, G.degree v ≤ 3) → G.IsPolyDensity d →
      d ≤ num 5 / num 6 → G.Schedulable :=
  fun h => junction_not_schedulable
    (h 28 junction _ junction_isTree junction_degree.1 junction_density (le_refl _))

/-- The recurrence time of an edge is the least upper bound of the numbers `d + 1` such that the edge
is missing on `d` consecutive days. It is at most `f` exactly if the edge occurs in every `f`
consecutive days. -/
theorem recurrence_le_iff (x : Nat → Bool) (f : Nat) :
    (∀ d t, (∀ i, i < d → x (t + i) = false) → d + 1 ≤ f) ↔
      0 < f ∧ ∀ t, ∃ i, i < f ∧ x (t + i) = true := by
  constructor
  · intro h
    refine ⟨h 0 0 fun i hi => by omega, fun t => ?_⟩
    apply Classical.byContradiction
    intro no
    have := h f t fun i hi => by
      cases e : x (t + i)
      · rfl
      · exact (no ⟨i, hi, e⟩).elim
    omega
  · rintro ⟨_, h⟩ d t none
    obtain ⟨i, hi, e⟩ := h t
    apply Classical.byContradiction
    intro lt
    rw [none i (by omega)] at e
    cases e

/-- The lists of residues printed in Section 5 of the paper. -/
def printed : Nat → List (List Nat)
  | 2 => [[0,1,3,4,6,8,10], [0,2,4,6,8,10]]
  | 3 => [[0,3,6,9], [0,2,5,6,9]]
  | 4 => [[0,3,6,8], [0,2,5,8], [0,4,8]]
  | 5 => [[0,3,7], [0,2,7], [0,4,8]]
  | 6 => [[0,6], [0,2,7]]
  | 7 => [[0,6], [0,5]]
  | 8 => [[0,6], [0,4]]
  | _ => [[0]]

/-- All rotations of the printed lists, as numbers. -/
def rotations (c : Nat) : List Nat :=
  (printed c).flatMap fun l => (List.range 12).map fun j =>
    l.foldr (fun i s => 2 ^ ((i + j) % 12) + s) 0

/-- The table used in the proof consists of exactly the rotations of the printed lists. -/
theorem table_eq_rotations : ∀ c, c ∈ classes →
    (∀ x, x ∈ table c → x ∈ rotations c) ∧ ∀ x, x ∈ rotations c → x ∈ table c := by
  decide +kernel

end PolyDensity
