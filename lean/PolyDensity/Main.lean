import PolyDensity.Positive
import PolyDensity.Junction
/-!
# The theorem of the paper

All definitions are in `Defs.lean`, the 28-vertex tree `junction` is in `Junction.lean`.
`K` is any ordered field, for example the real numbers.
-/
namespace PolyDensity
open OrderedField
namespace Instance
variable {n : Nat} {G : Instance n} {K : Type} [OrderedField K]

theorem weight_le {p : Nat} (h : 2 ≤ p) : (num (weight (cls p)) : K) ≤ num 420 * (1 / num p) := by
  have pp : 0 < p := by omega
  refine le_of_mul_le_mul_right (num_pos pp) ?_
  rw [mul_assoc, div_mul _ _ (num_ne pp), mul_one', ← num_mul]
  exact num_le (weight_mul_le h)

/-- Load below 5/6 and degree at most three give the condition used for the schedule. -/
theorem lightAt_of_load {v : Fin n} (deg : G.degree v ≤ 3) (h : G.load v < (num 5 / num 6 : K)) :
    G.LightAt v := by
  have h' : num 6 * G.load v < (num 5 : K) := by
    intro r
    refine h (le_of_mul_le_mul_right (num_pos (a := 6) (by decide)) ?_)
    rw [div_mul _ _ (num_ne (by decide)), mul_comm]; exact r
  have two : ∀ w, G.adj v w = true → 2 ≤ G.period v w := by
    intro w e
    have pos := G.period_pos v w e
    apply Classical.byContradiction
    intro lt
    have p1 : G.period v w = 1 := by omega
    have := foldr_le_sum _ (G.load_term_nonneg (K := K) v) [w] (by simp)
    simp only [List.foldr, if_pos e, add_zero, p1, num_one] at this
    rw [div_eq zero_ne_one'.symm (mul_one' (1 : K))] at this
    have := mul_le_mul_left (num_nonneg 6) this
    rw [mul_one'] at this
    exact h' (le_trans _ _ _ (num_le (by decide)) this)
  refine ⟨fun l nd sub => ?_, two, fun l nd sub => ?_⟩
  · refine Nat.le_trans ?_ deg
    unfold degree
    rw [List.countP_eq_length_filter]
    exact nodup_length_le l _ nd fun w hw => by
      simp [List.mem_filter, mem_finRange, sub w hw]
  · have a : (num (l.foldr (fun w s => weight (cls (G.period v w)) + s) 0) : K) ≤
        num 420 * l.foldr (fun w s => (if G.adj v w = true then 1 / num (G.period v w) else 0) + s)
          0 := by
      clear nd
      induction l with
      | nil => rw [List.foldr, List.foldr, num_zero, mul_zero]; exact le_refl _
      | cons w l ih =>
        simp only [List.foldr]
        rw [num_add, mul_add, if_pos (sub w List.mem_cons_self)]
        exact add_le_add' (weight_le (two w (sub w List.mem_cons_self)))
          (ih fun x hx => sub x (List.mem_cons_of_mem _ hx))
    have b := mul_le_mul_left (num_nonneg 420) (foldr_le_sum _ (G.load_term_nonneg (K := K) v) l nd)
    refine lt_of_num_lt (K := K) (lt_of_le_of_lt (le_trans _ _ _ a b) ?_)
    intro r
    have r : (num 350 : K) ≤ num 420 * G.load v := r
    rw [show 420 = 70 * 6 from rfl, show 350 = 70 * 5 from rfl, num_mul, num_mul, mul_assoc] at r
    refine h' (le_of_mul_le_mul_right (num_pos (a := 70) (by decide)) ?_)
    rw [mul_comm, mul_comm (num 6 * G.load v)]
    exact r
end Instance

variable {K : Type} [OrderedField K]

/-- **Below the threshold.** Every finite tree of maximum degree at most three whose poly density is
strictly less than 5/6 has a feasible schedule that repeats every 12 days. -/
theorem schedulable_below {n : Nat} (G : Instance n) (tree : G.IsTree) (deg : ∀ v, G.degree v ≤ 3)
    (d : K) (density : G.IsPolyDensity d) (h : d < num 5 / num 6) : G.SchedulableEvery 12 :=
  Instance.schedule_of_light tree fun v =>
    Instance.lightAt_of_load (deg v) (lt_of_le_of_lt (Instance.load_le_density density v) h)

/-- **At the threshold.** The tree `junction` has 28 vertices, maximum degree three and poly density
exactly 5/6, and it has no feasible schedule, periodic or not. -/
theorem junction_infeasible : junction.IsTree ∧ (∀ v, junction.degree v ≤ 3) ∧
    (∃ v, junction.degree v = 3) ∧ junction.IsPolyDensity (num 5 / num 6 : K) ∧
    ¬ junction.Schedulable :=
  ⟨junction_isTree, junction_degree.1, ⟨0, junction_degree.2⟩, junction_density,
    junction_not_schedulable⟩

/-- **The theorem of the paper**: both halves together. -/
theorem sharp_threshold (K : Type) [OrderedField K] :
    (∀ (n : Nat) (G : Instance n) (d : K), G.IsTree → (∀ v, G.degree v ≤ 3) → G.IsPolyDensity d →
      d < num 5 / num 6 → G.SchedulableEvery 12) ∧
    ∃ G : Instance 28, G.IsTree ∧ (∀ v, G.degree v ≤ 3) ∧ (∃ v, G.degree v = 3) ∧
      G.IsPolyDensity (num 5 / num 6 : K) ∧ ¬ G.Schedulable :=
  ⟨fun _ G d t g p h => schedulable_below G t g d p h, junction, junction_infeasible⟩

/-- **The question** whether every Decision Poly Scheduling instance with poly density `d ≤ 5/6` has
a schedule (Question 6.1 of arXiv:2411.06292). The answer is no. -/
theorem question_answer (K : Type) [OrderedField K] :
    ¬ ∀ (n : Nat) (G : Instance n) (d : K), G.IsPolyDensity d → d ≤ num 5 / num 6 →
      G.Schedulable :=
  fun h => junction_not_schedulable (h 28 junction _ junction_density (le_refl _))

/-- The poly densities of infeasible subcubic trees have a least element, and it is 5/6. -/
theorem least_infeasible_density (K : Type) [OrderedField K] :
    let Bad : K → Prop := fun d => ∃ (n : Nat) (G : Instance n), G.IsTree ∧ (∀ v, G.degree v ≤ 3) ∧
      G.IsPolyDensity d ∧ ¬ G.Schedulable
    Bad (num 5 / num 6) ∧ ∀ d, Bad d → num 5 / num 6 ≤ d := by
  refine ⟨⟨28, junction, junction_isTree, junction_degree.1, junction_density,
    junction_not_schedulable⟩, ?_⟩
  rintro d ⟨n, G, t, g, p, no⟩
  refine not_lt.1 fun h => no ?_
  obtain ⟨S, f, _⟩ := schedulable_below G t g d p h
  exact ⟨S, f⟩

/-- **The poly density of a tree** exists and is the largest load of a vertex. -/
theorem tree_density {n : Nat} (G : Instance n) (tree : G.IsTree) (d : K) :
    G.IsPolyDensity d ↔ (∀ v, G.load v ≤ d) ∧ ∃ v, G.load v = d :=
  tree.density_iff d

/-- For every graph, tree or not, the load of a vertex is at most the poly density. -/
theorem load_le_polyDensity {n : Nat} (G : Instance n) (d : K) (h : G.IsPolyDensity d)
    (v : Fin n) : G.load v ≤ d :=
  Instance.load_le_density h v

end PolyDensity

namespace PolyDensity
open OrderedField
variable {K : Type} [OrderedField K] {n : Nat}

/-- No assumption that the density maximum is attained is needed for trees. -/
theorem tree_density_exists (G : Instance n) (tree : G.IsTree) : ∃ d : K, G.IsPolyDensity d := by
  obtain ⟨Q, hQ⟩ := G.exists_multiple
  obtain ⟨a, ha⟩ := Instance.exists_max tree.1 (G.natLoad Q)
  refine ⟨G.load a, tree.density_of_max ?_⟩
  intro v
  refine le_of_mul_le_mul_right (num_pos (K := K) hQ.1) ?_
  rw [mul_comm, ← Instance.num_natLoad hQ, mul_comm (G.load a), ← Instance.num_natLoad hQ]
  exact num_le (ha v)

/-- The positive test can be applied directly at the vertices. -/
theorem schedule_from_loads (G : Instance n) (tree : G.IsTree) (deg : ∀ v, G.degree v ≤ 3)
    (light : ∀ v, G.load v < (num 5 / num 6 : K)) : G.SchedulableEvery 12 := by
  obtain ⟨d, hd⟩ := tree_density_exists (K := K) G tree
  obtain ⟨v, hv⟩ := ((tree_density G tree d).mp hd).2
  exact schedulable_below G tree deg d hd (hv ▸ light v)

end PolyDensity
