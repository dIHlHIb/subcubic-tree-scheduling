import PolyDensity.Colour
import PolyDensity.Branch
/-!
# The tree on 28 vertices (Sections 2 to 4)
-/
namespace PolyDensity
open OrderedField

/-- The edges `(u, v, period)`: three copies of a branch with nine edges, sharing the vertex 0. -/
def junctionEdges : List (Nat × Nat × Nat) :=
  [
    (0, 4, 4), (4, 5, 12), (4, 3, 2), (3, 1, 3), (1, 2, 6), (1, 6, 3),
     (6, 7, 2), (7, 8, 4), (7, 9, 12),
    (0, 13, 4), (13, 14, 12), (13, 12, 2), (12, 10, 3), (10, 11, 6), (10, 15, 3),
     (15, 16, 2), (16, 17, 4), (16, 18, 12),
    (0, 22, 4), (22, 23, 12), (22, 21, 2), (21, 19, 3), (19, 20, 6), (19, 24, 3),
     (24, 25, 2), (25, 26, 4), (25, 27, 12)]

/-- The listed edge `(a, b, f)` joins `u` and `v`. -/
def joins (u v : Nat) (e : Nat × Nat × Nat) : Bool :=
  (Nat.beq e.1 u && Nat.beq e.2.1 v) || (Nat.beq e.1 v && Nat.beq e.2.1 u)

theorem joins_comm (u v : Nat) : joins u v = joins v u := by
  funext e; exact Bool.or_comm _ _

/-- The instance with these edges. -/
def junction : Instance 28 where
  adj u v := junctionEdges.any (joins u v)
  period u v := match junctionEdges.find? (joins u v) with
    | some e => e.2.2
    | none => 0
  adj_symm u v := by rw [joins_comm]
  adj_irrefl := by decide +kernel
  period_symm u v := by rw [joins_comm]
  period_pos := by decide +kernel

/-- Every listed edge is an edge with the listed period, and there are 27 pairs `u < v` of
neighbours. -/
theorem junction_edges : (∀ u v : Fin 28, junction.adj u v = true →
      (u.val, v.val, junction.period u v) ∈ junctionEdges ∨
        (v.val, u.val, junction.period u v) ∈ junctionEdges) ∧
    (∀ e, e ∈ junctionEdges → ∃ u v : Fin 28, e = (u.val, v.val, junction.period u v) ∧
      junction.adj u v = true) ∧
    junctionEdges.length = 27 ∧
    ((Instance.pairs 28).countP fun e => decide (e.1 < e.2) && junction.adj e.1 e.2) = 27 := by
  refine ⟨by decide +kernel, ?_, by decide, by decide +kernel⟩
  have : ∀ e, e ∈ junctionEdges → ∃ h : e.1 < 28 ∧ e.2.1 < 28,
      e.2.2 = junction.period ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ ∧
        junction.adj ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ = true := by decide +kernel
  intro e he
  obtain ⟨h, a, b⟩ := this e he
  exact ⟨_, _, by rw [← a], b⟩

def junctionPar (v : Fin 28) : Fin 28 :=
  match junctionEdges.find? fun (_, b, _) => b == v.val with
  | some (a, _, _) => Fin.ofNat' 28 a
  | none => 0

def junctionDep (v : Fin 28) : Nat :=
  if v.val = 0 then 0 else [6, 3, 4, 2, 1, 2, 4, 5, 6].getD (v.val % 9) 0

theorem junction_rooted : junction.Rooted junctionPar junctionDep :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem junction_isTree : junction.IsTree :=
  Instance.isTree_of_parent (by decide) junction_rooted

theorem junction_degree : (∀ v, junction.degree v ≤ 3) ∧ junction.degree 0 = 3 := by
  decide +kernel

theorem junction_multiple : junction.Multiple 12 := ⟨by decide, by decide +kernel⟩

theorem junction_load : (∀ v, junction.natLoad 12 v ≤ 10) ∧ junction.natLoad 12 1 = 10 := by
  decide +kernel

theorem junction_density {K : Type} [OrderedField K] :
    junction.IsPolyDensity (num 5 / num 6 : K) := by
  have h6 : (num 6 : K) ≠ 0 := num_ne (by decide)
  have h12 : (0 : K) < num 12 := num_pos (by decide)
  have e : (num 5 / num 6 : K) * num 12 = num 10 := by
    rw [show 12 = 6 * 2 from rfl, num_mul, ← mul_assoc, div_mul _ _ h6, ← num_mul]
  refine (junction_isTree.density_iff _).2 ⟨fun v => ?_, 1, ?_⟩
  · refine le_of_mul_le_mul_right h12 ?_
    rw [e, mul_comm, ← Instance.num_natLoad junction_multiple]
    exact num_le (junction_load.1 v)
  · refine mul_right_cancel (ne_of_lt h12).symm ?_
    rw [e, mul_comm, ← Instance.num_natLoad junction_multiple, junction_load.2]

/-! ## No schedule -/

namespace Instance
variable {n : Nat} {G : Instance n} {S : Nat → EdgeSet n}

/-- The first `m` days `S 0, ..., S (m-1)` are matchings, and every window of `period u v` days that
lies within them contains the edge `u v`. -/
structure FeasibleFor (G : Instance n) (m : Nat) (S : Nat → EdgeSet n) : Prop where
  matching : ∀ t, t < m → G.Matching (S t)
  window : ∀ u v, G.adj u v = true → ∀ t, t + G.period u v ≤ m →
    ∃ i, i < G.period u v ∧ S (t + i) u v = true

theorem Feasible.first (h : G.Feasible S) (m : Nat) : G.FeasibleFor m S :=
  ⟨fun t _ => h.matching t, fun u v e t _ => h.window u v e t⟩

/-- The fork `f` carries the outlet to `a`, the 12-edge to `x` and the 2-edge to `y`, and `y`
carries the 3-edge to `c`. -/
def ArmAt (G : Instance n) (a f x y c : Fin n) : Prop :=
  (G.adj f a = true ∧ G.period f a = 4) ∧ (G.adj f x = true ∧ G.period f x = 12) ∧
    (G.adj f y = true ∧ G.period f y = 2) ∧ (G.adj c y = true ∧ G.period c y = 3) ∧
    a ≠ x ∧ a ≠ y ∧ x ≠ y ∧ f ≠ c

theorem FeasibleFor.arm (h : G.FeasibleFor 36 S) {a f x y c : Fin n} (e : G.ArmAt a f x y c) :
    Arm (fun t => S t f a) (fun t => S t f x) (fun t => S t f y) (fun t => S t c y) := by
  obtain ⟨⟨e1, p1⟩, ⟨e2, p2⟩, ⟨e3, p3⟩, ⟨e4, p4⟩, n1, n2, n3, n4⟩ := e
  have w1 := h.window _ _ e1
  have w2 := h.window _ _ e2
  have w3 := h.window _ _ e3
  have w4 := h.window _ _ e4
  rw [p1] at w1; rw [p2] at w2; rw [p3] at w3; rw [p4] at w4
  refine ⟨fun t k p q => n1 ((h.matching t k).unique f _ _ p q),
    fun t k p q => n2 ((h.matching t k).unique f _ _ p q),
    fun t k p q => n3 ((h.matching t k).unique f _ _ p q),
    fun t k p q => n4 ((h.matching t k).unique y _ _ (((h.matching t k).symm _ _).trans p)
      (((h.matching t k).symm _ _).trans q)), fun t k => ?_, w2, fun t k => ?_, fun t k => ?_⟩
  · obtain ⟨i, hi, r⟩ := w1 t k
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact .inl r
    · exact .inr (.inl r)
    · exact .inr (.inr (.inl r))
    · exact .inr (.inr (.inr r))
  · obtain ⟨i, hi, r⟩ := w3 t k
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact .inl r
    · exact .inr r
  · obtain ⟨i, hi, r⟩ := w4 t k
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact .inl r
    · exact .inr (.inl r)
    · exact .inr (.inr r)

theorem FeasibleFor.center (h : G.FeasibleFor 36 S) {c y y' z : Fin n}
    (e : (G.adj c z = true ∧ G.period c z = 6) ∧ y ≠ y' ∧ y ≠ z ∧ y' ≠ z) :
    Center (fun t => S t c y) (fun t => S t c y') (fun t => S t c z) := by
  obtain ⟨⟨e1, p1⟩, n1, n2, n3⟩ := e
  have w := h.window _ _ e1
  rw [p1] at w
  refine ⟨fun t k p q => n1 ((h.matching t k).unique c _ _ p q),
    fun t k p q => n2 ((h.matching t k).unique c _ _ p q),
    fun t k p q => n3 ((h.matching t k).unique c _ _ p q), fun t k => ?_⟩
  obtain ⟨i, hi, r⟩ := w t k
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl r
  · exact .inr (.inl r)
  · exact .inr (.inr (.inl r))
  · exact .inr (.inr (.inr (.inl r)))
  · exact .inr (.inr (.inr (.inr (.inl r))))
  · exact .inr (.inr (.inr (.inr (.inr r))))
end Instance

instance {n : Nat} (G : Instance n) (a f x y c : Fin n) : Decidable (G.ArmAt a f x y c) := by
  unfold Instance.ArmAt; infer_instance

/-- Already the first 36 days are impossible. -/
theorem junction_not_36 : ¬ ∃ S, junction.FeasibleFor 36 S := by
  rintro ⟨S, h⟩
  have b₁ := outlet_residues (h.arm (a := 0) (f := 4) (x := 5) (y := 3) (c := 1) (by decide +kernel))
    (h.arm (a := 8) (f := 7) (x := 9) (y := 6) (c := 1) (by decide +kernel))
    (h.center (z := 2) (by decide +kernel))
  have b₂ := outlet_residues
    (h.arm (a := 0) (f := 13) (x := 14) (y := 12) (c := 10) (by decide +kernel))
    (h.arm (a := 17) (f := 16) (x := 18) (y := 15) (c := 10) (by decide +kernel))
    (h.center (z := 11) (by decide +kernel))
  have b₃ := outlet_residues
    (h.arm (a := 0) (f := 22) (x := 23) (y := 21) (c := 19) (by decide +kernel))
    (h.arm (a := 26) (f := 25) (x := 27) (y := 24) (c := 19) (by decide +kernel))
    (h.center (z := 20) (by decide +kernel))
  have dis : ∀ f f' : Fin 28, f ≠ f' → ∀ t, t < 36 → S t f 0 = true → S t f' 0 = true → False :=
    fun f f' ne t k p q => ne ((h.matching t k).unique 0 _ _ (((h.matching t k).symm _ _).trans p)
      (((h.matching t k).symm _ _).trans q))
  exact no_three b₁ b₂ b₃ (dis 4 13 (by decide)) (dis 4 22 (by decide)) (dis 13 22 (by decide))

theorem junction_not_schedulable : ¬ junction.Schedulable :=
  fun ⟨S, h⟩ => junction_not_36 ⟨S, h.first 36⟩

end PolyDensity
