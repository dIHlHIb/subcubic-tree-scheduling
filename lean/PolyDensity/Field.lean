import PolyDensity.Defs
/-!
# Arithmetic in an ordered field, and finite sums
-/
namespace PolyDensity
open OrderedField
variable {K : Type} [OrderedField K]

instance : Std.Associative (α := K) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := K) (· + ·) := ⟨add_comm⟩
instance : Std.Associative (α := K) (· * ·) := ⟨mul_assoc⟩
instance : Std.Commutative (α := K) (· * ·) := ⟨mul_comm⟩

theorem mul_one' (a : K) : a * 1 = a := mul_one a
theorem one_mul (a : K) : 1 * a = a := by rw [mul_comm]; exact mul_one a
theorem zero_add (a : K) : 0 + a = a := by rw [add_comm]; exact add_zero a
theorem zero_ne_one' : (0 : K) ≠ 1 := zero_ne_one
theorem le_refl (a : K) : a ≤ a := (le_total a a).elim id id
theorem le_of_eq {a b : K} (h : a = b) : a ≤ b := h ▸ le_refl a
theorem not_lt {a b : K} : ¬ a < b ↔ b ≤ a := Classical.not_not
theorem not_le {a b : K} : ¬ b ≤ a ↔ a < b := Iff.rfl
theorem le_of_lt {a b : K} (h : a < b) : a ≤ b := (le_total a b).resolve_right h
theorem lt_of_le_of_lt {a b c : K} (h : a ≤ b) (h' : b < c) : a < c :=
  fun e => h' (le_trans _ _ _ e h)
theorem lt_of_lt_of_le {a b c : K} (h : a < b) (h' : b ≤ c) : a < c :=
  fun e => h (le_trans _ _ _ h' e)
theorem ne_of_lt {a b : K} (h : a < b) : a ≠ b := fun e => h (le_of_eq e.symm)
theorem lt_of_le_of_ne {a b : K} (h : a ≤ b) (n : a ≠ b) : a < b :=
  fun e => n (le_antisymm _ _ h e)

theorem add_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  have := congrArg (· + -c) h
  simpa only [add_assoc, add_neg, add_zero] using this

theorem le_of_add_le {a b c : K} (h : a + c ≤ b + c) : a ≤ b := by
  have := add_le_add _ _ (-c) h
  simpa only [add_assoc, add_neg, add_zero] using this

theorem add_le_add' {a b c d : K} (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d := by
  refine le_trans _ _ _ (add_le_add _ _ c h) ?_
  rw [add_comm b c, add_comm b d]
  exact add_le_add _ _ b h'

theorem le_add_right {a b : K} (h : 0 ≤ b) : a ≤ a + b := by
  have := add_le_add' (le_refl a) h
  rwa [add_zero] at this

theorem le_add_left {a b : K} (h : 0 ≤ b) : a ≤ b + a := by
  rw [add_comm]; exact le_add_right h

theorem add_nonneg {a b : K} (h : 0 ≤ a) (h' : 0 ≤ b) : 0 ≤ a + b :=
  le_trans _ _ _ h (le_add_right h')

theorem mul_zero (a : K) : a * 0 = 0 := by
  have : a * 0 + a * 0 = 0 + a * 0 := by rw [← mul_add, zero_add, zero_add]
  exact add_cancel this

theorem zero_mul (a : K) : 0 * a = 0 := by rw [mul_comm]; exact mul_zero a

theorem add_mul (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem sub_nonneg {a b : K} (h : a ≤ b) : 0 ≤ b + -a := by
  have := add_le_add _ _ (-a) h
  rwa [add_neg] at this

theorem mul_le_mul_left {a b c : K} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  have h1 := mul_nonneg _ _ hc (sub_nonneg h)
  have h2 := add_le_add _ _ (c * a) h1
  rw [zero_add, ← mul_add] at h2
  have : b + -a + a = b := by rw [add_assoc, add_comm (-a) a, add_neg, add_zero]
  rwa [this] at h2

theorem mul_le_mul_right {a b c : K} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c := by
  rw [mul_comm a, mul_comm b]; exact mul_le_mul_left hc h

theorem zero_le_one : (0 : K) ≤ 1 := by
  rcases le_total (0 : K) 1 with h | h
  · exact h
  · have h1 : (0 : K) ≤ -1 := by
      have := add_le_add _ _ (-1 : K) h
      rwa [add_neg, zero_add] at this
    have h2 := mul_nonneg _ _ h1 h1
    have h3 : (-1 : K) * -1 = 1 := by
      have e1 : (-1 : K) * -1 + -1 = 1 + -1 := by
        have : (-1 : K) * -1 + (-1) * 1 = -1 * (-1 + 1) := (mul_add _ _ _).symm
        rw [mul_one'] at this
        rw [this, add_comm (-1 : K) 1, add_neg, mul_zero]
      exact add_cancel e1
    rwa [h3] at h2

theorem zero_lt_one : (0 : K) < 1 := lt_of_le_of_ne zero_le_one zero_ne_one'

/-! ## Division -/

theorem mul_right_cancel {a b c : K} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have e : c * (1 / c) = 1 := by rw [mul_comm]; exact div_mul _ _ hc
  have := congrArg (· * (1 / c)) h
  simpa only [mul_assoc, e, mul_one'] using this

theorem div_eq {a b c : K} (hb : b ≠ 0) (h : c * b = a) : a / b = c :=
  mul_right_cancel hb ((div_mul a b hb).trans h.symm)

theorem le_of_mul_le_mul_right {a b c : K} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  rcases le_total a b with e | e
  · exact e
  · have := le_antisymm _ _ h (mul_le_mul_right (le_of_lt hc) e)
    exact le_of_eq (mul_right_cancel (ne_of_lt hc).symm this)

theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  exact ha (mul_right_cancel hb (h.trans (zero_mul b).symm))

theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  lt_of_le_of_ne (mul_nonneg _ _ (le_of_lt ha) (le_of_lt hb))
    (mul_ne_zero (ne_of_lt ha).symm (ne_of_lt hb).symm).symm

theorem one_div_pos {a : K} (h : 0 < a) : 0 < 1 / a := by
  have e := div_mul 1 a (ne_of_lt h).symm
  intro h'
  have := mul_le_mul_right (le_of_lt h) h'
  rw [e, zero_mul] at this
  exact zero_lt_one this

theorem one_div_one_div {a : K} (h : 0 < a) : 1 / (1 / a) = a :=
  div_eq (ne_of_lt (one_div_pos h)).symm (by
    rw [mul_comm]; exact div_mul 1 a (ne_of_lt h).symm)

/-! ## Natural numbers -/

theorem num_zero : (num 0 : K) = 0 := rfl
theorem num_one : (num 1 : K) = 1 := zero_add 1

theorem num_add (a b : Nat) : (num (a + b) : K) = num a + num b := by
  induction b with
  | zero => exact (add_zero _).symm
  | succ b ih => show num (a + b) + 1 = num a + (num b + 1); rw [ih, add_assoc]

theorem num_mul (a b : Nat) : (num (a * b) : K) = num a * num b := by
  induction b with
  | zero => exact (mul_zero _).symm
  | succ b ih => 
    show num (a * b + a) = num a * (num b + 1)
    rw [num_add, ih, mul_add, mul_one']

theorem num_nonneg (a : Nat) : (0 : K) ≤ num a := by
  induction a with
  | zero => exact le_refl _
  | succ a ih => exact add_nonneg ih zero_le_one

theorem num_pos {a : Nat} (h : 0 < a) : (0 : K) < num a := by
  cases a with
  | zero => omega
  | succ a => exact lt_of_lt_of_le zero_lt_one (le_add_left (num_nonneg a))

theorem num_ne {a : Nat} (h : 0 < a) : (num a : K) ≠ 0 := (ne_of_lt (num_pos h)).symm

theorem num_le {a b : Nat} (h : a ≤ b) : (num a : K) ≤ num b := by
  obtain ⟨c, rfl⟩ := Nat.le.dest h
  rw [num_add]
  exact le_add_right (num_nonneg c)

theorem num_lt {a b : Nat} (h : a < b) : (num a : K) < num b := by
  obtain ⟨c, rfl⟩ := Nat.le.dest h
  intro e
  rw [show a.succ + c = a + (c + 1) by omega, num_add] at e
  have e' : num a + num (c + 1) ≤ num a + (0 : K) := by rwa [add_zero]
  rw [add_comm (num a : K), add_comm (num a : K) 0] at e'
  exact num_pos (K := K) (Nat.succ_pos c) (le_of_add_le e')

theorem lt_of_num_lt {a b : Nat} (h : (num a : K) < num b) : a < b :=
  Nat.lt_of_not_le fun e => h (num_le e)

theorem num_inj {a b : Nat} (h : (num a : K) = num b) : a = b := by
  apply Nat.le_antisymm <;> apply Nat.le_of_not_lt <;> intro e
  · exact ne_of_lt (num_lt (K := K) e) h.symm
  · exact ne_of_lt (num_lt (K := K) e) h

/-! ## Finite sums -/

theorem sum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) : sum n f = sum n g := by
  rw [show f = g from funext h]

theorem sum_zero (n : Nat) : sum n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => show sum n (fun _ => (0 : K)) + 0 = 0; rw [ih, add_zero]

theorem sum_add {n : Nat} (f g : Fin n → K) : sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => exact (add_zero 0).symm
  | succ n ih => simp only [sum, ih]; ac_rfl

theorem sum_le {n : Nat} {f g : Fin n → K} (h : ∀ i, f i ≤ g i) : sum n f ≤ sum n g := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact add_le_add' (ih fun i => h _) (h _)

theorem sum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, 0 ≤ f i) : 0 ≤ sum n f := by
  have := sum_le (f := fun _ => (0 : K)) h
  rwa [sum_zero] at this

theorem mul_sum {n : Nat} (c : K) (f : Fin n → K) : c * sum n f = sum n fun i => c * f i := by
  induction n with
  | zero => exact mul_zero c
  | succ n ih => simp only [sum, mul_add, ih]

theorem sum_single {n : Nat} (a : Fin n) (f : Fin n → K) :
    sum n (fun i => if i = a then f i else 0) = f a := by
  induction n with
  | zero => exact a.elim0
  | succ n ih =>
    simp only [sum]
    by_cases h : a = Fin.last n
    · subst h
      have : (fun i : Fin n => if i.castSucc = Fin.last n then f i.castSucc else 0) =
          fun _ => (0 : K) := by
        funext i
        rw [if_neg]
        intro e; have := congrArg Fin.val e; simp at this; omega
      rw [this, sum_zero, zero_add, if_pos rfl]
    · have ha : a.val < n := by
        have := a.isLt
        have : a.val ≠ n := fun e => h (Fin.ext e)
        omega
      let b : Fin n := ⟨a.val, ha⟩
      have hb : a = b.castSucc := Fin.ext rfl
      rw [if_neg (fun e => h e.symm), add_zero]
      have : (fun i : Fin n => if i.castSucc = a then f i.castSucc else 0) =
          fun i : Fin n => if i = b then f i.castSucc else (0 : K) := by
        funext i
        have : i.castSucc = a ↔ i = b := by rw [hb]; exact Fin.castSucc_inj
        simp only [this]
      rw [this, ih b fun i => f i.castSucc, ← hb]

theorem sum_comm {n m : Nat} (f : Fin n → Fin m → K) :
    sum n (fun i => sum m fun j => f i j) = sum m fun j => sum n fun i => f i j := by
  induction n with
  | zero => exact (sum_zero m).symm
  | succ n ih => simp only [sum, ih, sum_add]

/-- A sum over a list without repetitions is at most the full sum. -/
theorem list_sum_le {n : Nat} (f : Fin n → K) (h : ∀ i, 0 ≤ f i) : ∀ l : List (Fin n), l.Nodup →
    ∃ g : Fin n → K, (∀ i, g i ≤ f i) ∧ (∀ i, i ∉ l → g i = 0) ∧
      sum n g = l.foldr (fun i s => f i + s) 0
  | [], _ => ⟨fun _ => 0, h, fun _ _ => rfl, sum_zero n⟩
  | a :: l, nd => by
    obtain ⟨ha, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨g, g1, g2, g3⟩ := list_sum_le f h l nd
    refine ⟨fun i => (if i = a then f i else 0) + g i, fun i => ?_, fun i hi => ?_, ?_⟩
    · by_cases e : i = a
      · subst e; simp only [if_true]; rw [g2 i ha, add_zero]; exact le_refl _
      · simp only [if_neg e]; rw [zero_add]; exact g1 i
    · have h1 : i ≠ a := fun e => hi (e ▸ List.mem_cons_self)
      simp only [if_neg h1]
      rw [zero_add, g2 i fun e => hi (List.mem_cons_of_mem _ e)]
    · rw [sum_add, sum_single, g3]; rfl

theorem foldr_le_sum {n : Nat} (f : Fin n → K) (h : ∀ i, 0 ≤ f i) (l : List (Fin n))
    (nd : l.Nodup) : l.foldr (fun i s => f i + s) 0 ≤ sum n f := by
  obtain ⟨g, g1, _, g3⟩ := list_sum_le f h l nd
  rw [← g3]; exact sum_le g1

/-- A sum with at most one nonzero term, all terms being `c` or `0`. -/
theorem sum_one_le {n : Nat} (c : K) (hc : 0 ≤ c) (p : Fin n → Bool)
    (h : ∀ i j, p i = true → p j = true → i = j) : sum n (fun i => if p i = true then c else 0) ≤ c := by
  by_cases e : ∃ a, p a = true
  · obtain ⟨a, ha⟩ := e
    have : (fun i => if p i = true then c else 0) = fun i => if i = a then c else 0 := by
      funext i
      by_cases hi : p i = true
      · rw [if_pos hi, if_pos (h _ _ hi ha)]
      · rw [if_neg hi, if_neg fun (e : i = a) => hi (e ▸ ha)]
    rw [this, sum_single a fun _ => c]; exact le_refl _
  · have : (fun i => if p i = true then c else 0) = fun _ => (0 : K) := by
      funext i; rw [if_neg fun hi => e ⟨i, hi⟩]
    rw [this, sum_zero]; exact hc

end PolyDensity
