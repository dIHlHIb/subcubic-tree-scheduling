import PolyDensity.Table
/-!
# From the table to actual periods
-/
namespace PolyDensity

/-- The class of a period. -/
def cls (p : Nat) : Nat := if p ≤ 7 then p else if p ≤ 12 then 8 else 13

/-- The pattern `x` may be used for an edge of period `p`. -/
def Good (p x : Nat) : Prop := x ∈ table (cls p)

theorem cls_mem {p : Nat} (h : 2 ≤ p) : cls p ∈ classes := by
  unfold cls
  split
  · have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · split <;> decide

theorem weight_mul_le {p : Nat} (h : 2 ≤ p) : weight (cls p) * p ≤ 420 := by
  unfold cls
  split
  · have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · split
    · show 35 * p ≤ 420; omega
    · show 0 * p ≤ 420; omega

/-- A pattern allowed for the period `p` meets any `p` consecutive days. -/
theorem Good.window {p x : Nat} (h : 2 ≤ p) (g : Good p x) (t : Nat) :
    ∃ i, i < p ∧ x.testBit ((t + i) % 12) = true := by
  have w := windows_true
  simp only [List.all_eq_true, List.any_eq_true, List.mem_range] at w
  obtain ⟨i, hi, e⟩ := w _ (cls_mem h) x g (t % 12) (Nat.mod_lt _ (by decide))
  refine ⟨i, ?_, ?_⟩
  · have : min (cls p) 12 ≤ p := by
      unfold cls
      split
      · omega
      · split <;> omega
    omega
  · rw [← e]; congr 1; omega

theorem extend_le {p q r x : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (le : cls q ≤ cls r)
    (hw : weight (cls p) + weight (cls q) + weight (cls r) < 350) (gx : Good p x) :
    ∃ y z, Good q y ∧ Good r z ∧ x &&& y = 0 ∧ x &&& z = 0 ∧ y &&& z = 0 := by
  have e := extAll_true _ (cls_mem hp)
  simp only [extAll, List.all_eq_true] at e
  have e := e _ (cls_mem hq) _ (cls_mem hr)
  simp only [hw, Nat.not_lt.2 le, decide_true, decide_false, Bool.not_true, Bool.false_or, ext,
    List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨y, hy, xy, z, hz, xz, yz⟩ := e x gx
  exact ⟨y, z, hy, hz, xy, xz, yz⟩

/-- The finite lemma of Section 5 for actual periods. -/
theorem extend {p q r x : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hw : weight (cls p) + weight (cls q) + weight (cls r) < 350) (gx : Good p x) :
    ∃ y z, Good q y ∧ Good r z ∧ x &&& y = 0 ∧ x &&& z = 0 ∧ y &&& z = 0 := by
  by_cases le : cls q ≤ cls r
  · exact extend_le hp hq hr le hw gx
  · obtain ⟨y, z, a, b, c, d, e⟩ := extend_le hp hr hq (by omega) (by omega) gx
    exact ⟨z, y, b, a, d, c, by rw [Nat.and_comm]; exact e⟩

theorem good_exists {p : Nat} (h : 2 ≤ p) : ∃ x, Good p x := by
  have : ∀ c, c ∈ classes → ∃ x, x ∈ table c := by
    intro c hc
    have : ∀ c, c ∈ classes → (table c).head? ≠ none := by decide
    cases e : table c with
    | nil => exact (this c hc (by rw [e]; rfl)).elim
    | cons a l => exact ⟨a, List.mem_cons_self⟩
  exact this _ (cls_mem h)

theorem disjoint_days {x y : Nat} (h : x &&& y = 0) (d : Nat) (hx : x.testBit d = true)
    (hy : y.testBit d = true) : False := by
  have := Nat.testBit_and x y d
  rw [h, hx, hy] at this
  simp at this

end PolyDensity
