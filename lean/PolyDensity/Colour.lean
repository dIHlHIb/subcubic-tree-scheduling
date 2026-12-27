import PolyDensity.Load
/-!
# On a tree the poly density is the largest load

The upper bound of Section 2: a colouring of the edges with `N` colours, each edge `e` having
`Q / f_e` of them, such that every colour is a matching.
-/
namespace PolyDensity
open OrderedField

/-! ## Counting colours -/

/-- The number of `c < N` with `F c`. -/
def cnt : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | N + 1, F => cnt N F + if F N = true then 1 else 0

theorem cnt_congr {F G : Nat → Bool} : ∀ N, (∀ c, c < N → F c = G c) → cnt N F = cnt N G
  | 0, _ => rfl
  | N + 1, h => by
    rw [cnt, cnt, cnt_congr N fun c hc => h c (by omega), h N (by omega)]

theorem cnt_none (N : Nat) : cnt N (fun _ => false) = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => rw [cnt, ih]; rfl

theorem cnt_not (N : Nat) (F : Nat → Bool) : cnt N (fun c => !F c) + cnt N F = N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [cnt]; by_cases a : F N = true <;> simp [a] <;> omega

theorem cnt_or (N : Nat) (F G : Nat → Bool) (h : ∀ c, F c = true → G c = true → False) :
    cnt N (fun c => F c || G c) = cnt N F + cnt N G := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [cnt, ih]
    have := h N
    by_cases a : F N = true <;> by_cases b : G N = true
    · exact (this a b).elim
    · simp [a, b]; omega
    · simp [a, b]; omega
    · simp [a, b]

theorem pick (F : Nat → Bool) (k : Nat) : ∀ N, k ≤ cnt N F →
    ∃ G : Nat → Bool, (∀ c, G c = true → F c = true) ∧ cnt N G = k
  | 0, h => ⟨fun _ => false, fun _ e => (by cases e), by simp [cnt] at h; simp [cnt, h]⟩
  | N + 1, h => by
    by_cases le : k ≤ cnt N F
    · obtain ⟨G, sub, e⟩ := pick F k N le
      refine ⟨fun c => decide (c < N) && G c, fun c hc => ?_, ?_⟩
      · simp only [Bool.and_eq_true] at hc; exact sub c hc.2
      · rw [cnt, cnt_congr (G := G) N fun c hc => by simp [hc], e]
        simp
    · refine ⟨F, fun _ e => e, ?_⟩
      rw [cnt] at h ⊢
      by_cases e : F N = true
      · rw [if_pos e] at h ⊢; omega
      · rw [if_neg e] at h; omega

/-- Greedy choice of disjoint colour sets of sizes `k w`, all avoiding `U`. -/
theorem greedy {n : Nat} (N : Nat) (k : Fin n → Nat) : ∀ (l : List (Fin n)) (U : Nat → Bool),
    l.Nodup → cnt N U + l.foldr (fun w s => k w + s) 0 ≤ N →
    ∃ m : Fin n → Nat → Bool, (∀ w, w ∈ l → cnt N (m w) = k w) ∧
      (∀ w, w ∈ l → ∀ c, m w c = true → U c = true → False) ∧
      ∀ a b, a ∈ l → b ∈ l → a ≠ b → ∀ c, m a c = true → m b c = true → False
  | [], _, _, _ => ⟨fun _ _ => false, by simp, by simp, by simp⟩
  | a :: l, U, nd, h => by
    obtain ⟨ha, nd⟩ := List.nodup_cons.1 nd
    simp only [List.foldr] at h
    have hf := cnt_not N U
    obtain ⟨C, sub, e⟩ := pick (fun c => !U c) (k a) N (by omega)
    have dis : ∀ c, U c = true → C c = true → False := by
      intro c hu hc
      have := sub c hc
      simp [hu] at this
    obtain ⟨m, m1, m2, m3⟩ := greedy N k l (fun c => U c || C c) nd (by
      rw [cnt_or N U C dis]; omega)
    have ne : ∀ w, w ∈ l → w ≠ a := fun w hw r => ha (r ▸ hw)
    refine ⟨fun w => if w = a then C else m w, ?_, ?_, ?_⟩
    · intro w hw
      by_cases r : w = a
      · subst r; simpa using e
      · simp only [if_neg r]; exact m1 w ((List.mem_cons.1 hw).resolve_left r)
    · intro w hw c hc hu
      by_cases r : w = a
      · simp only [if_pos r] at hc; exact dis c hu hc
      · simp only [if_neg r] at hc
        exact m2 w ((List.mem_cons.1 hw).resolve_left r) c hc (by simp [hu])
    · intro x y hx hy xy c hc hc'
      by_cases r : x = a <;> by_cases q : y = a
      · exact xy (r.trans q.symm)
      · simp only [if_pos r, if_neg q] at hc hc'
        exact m2 y ((List.mem_cons.1 hy).resolve_left q) c hc' (by simp [hc])
      · simp only [if_neg r, if_pos q] at hc hc'
        exact m2 x ((List.mem_cons.1 hx).resolve_left r) c hc (by simp [hc'])
      · simp only [if_neg r, if_neg q] at hc hc'
        exact m3 x y ((List.mem_cons.1 hx).resolve_left r) ((List.mem_cons.1 hy).resolve_left q)
          xy c hc hc'

namespace Instance
variable {n : Nat} {G : Instance n} {K : Type} [OrderedField K]

/-- Colours for the edges of a tree. -/
theorem IsTree.colours (T : G.IsTree) (N : Nat) (k : Fin n → Fin n → Nat)
    (ks : ∀ u v, k u v = k v u)
    (room : ∀ v (l : List (Fin n)), l.Nodup → (∀ w, w ∈ l → G.adj v w = true) →
      l.foldr (fun w s => k v w + s) 0 ≤ N) :
    ∃ C : Fin n → Fin n → Nat → Bool, (∀ u v, C u v = C v u) ∧
      (∀ u v, G.adj u v = true → cnt N (C u v) = k u v) ∧
      ∀ v a b, G.adj v a = true → G.adj v b = true → a ≠ b →
        ∀ c, C v a c = true → C v b c = true → False := by
  obtain ⟨C, sym, loc⟩ := T.assign (X := Nat → Bool) (fun u v x => cnt N x = k u v)
    (fun v m => (∀ w, G.adj v w = true → cnt N (m w) = k v w) ∧
      ∀ a b, G.adj v a = true → G.adj v b = true → a ≠ b → ∀ c, m a c = true → m b c = true → False)
    (fun u v x h => h.trans (ks u v))
    (fun v m m' e ⟨p, q⟩ => ⟨fun w hw => by rw [← e w hw]; exact p w hw,
      fun a b ha hb ne c => by rw [← e a ha, ← e b hb]; exact q a b ha hb ne c⟩)
    (fun v m w h e => h.1 w e)
    (fun v => by
      let l := (List.finRange n).filter fun w => G.adj v w
      have mem : ∀ w, w ∈ l ↔ G.adj v w = true := by
        intro w; simp [l, List.mem_filter, mem_finRange]
      have nd : l.Nodup := (nodup_finRange n).filter _
      obtain ⟨m, m1, _, m3⟩ := greedy N (k v) l (fun _ => false) nd (by
        rw [cnt_none, Nat.zero_add]; exact room v l nd fun w h => (mem w).1 h)
      exact ⟨m, fun w hw => m1 w ((mem w).2 hw),
        fun a b ha hb => m3 a b ((mem a).2 ha) ((mem b).2 hb)⟩)
    (fun v u x e hx => by
      let l := (List.finRange n).filter fun w => G.adj v w && decide (w ≠ u)
      have mem : ∀ w, w ∈ l ↔ G.adj v w = true ∧ w ≠ u := by
        intro w; simp [l, List.mem_filter, mem_finRange]
      have nd : l.Nodup := (nodup_finRange n).filter _
      have r := room v (u :: l) (List.nodup_cons.2 ⟨fun hu => ((mem u).1 hu).2 rfl, nd⟩) (by
        intro w hw
        rcases List.mem_cons.1 hw with h | h
        · rw [h]; exact e
        · exact ((mem w).1 h).1)
      simp only [List.foldr] at r
      have hx' : cnt N x = k v u := hx
      obtain ⟨m, m1, m2, m3⟩ := greedy N (k v) l x nd (by rw [hx']; exact r)
      refine ⟨fun w => if w = u then x else m w, ⟨?_, ?_⟩, by simp⟩
      · intro w hw
        by_cases r : w = u
        · subst r; simpa using hx'
        · simp only [if_neg r]; exact m1 w ((mem w).2 ⟨hw, r⟩)
      · intro a b ha hb ne c hc hc'
        by_cases r : a = u <;> by_cases q : b = u
        · exact ne (r.trans q.symm)
        · simp only [if_pos r, if_neg q] at hc hc'
          exact m2 b ((mem b).2 ⟨hb, q⟩) c hc' hc
        · simp only [if_neg r, if_pos q] at hc hc'
          exact m2 a ((mem a).2 ⟨ha, r⟩) c hc hc'
        · simp only [if_neg r, if_neg q] at hc hc'
          exact m3 a b ((mem a).2 ⟨ha, r⟩) ((mem b).2 ⟨hb, q⟩) ne c hc hc')
  exact ⟨C, sym, fun u v => (loc u).1 v, fun v a b => (loc v).2 a b⟩

theorem sum_cnt (a : K) (F : Nat → Bool) : ∀ N,
    sum N (fun c => if F c.val = true then a else 0) = num (cnt N F) * a
  | 0 => (zero_mul a).symm
  | N + 1 => by
    show sum N (fun c => if F c.val = true then a else 0) + (if F N = true then a else 0) = _
    rw [sum_cnt a F N, cnt, num_add, add_mul]
    by_cases e : F N = true
    · rw [if_pos e, if_pos e, num_one, one_mul]
    · rw [if_neg e, if_neg e, num_zero, zero_mul]

theorem num_div {Q f : Nat} (hf : 0 < f) (h : f ∣ Q) : (num (Q / f) : K) = num Q * (1 / num f) := by
  refine mul_right_cancel (num_ne hf) ?_
  rw [mul_assoc, div_mul _ _ (num_ne hf), mul_one', ← num_mul, Nat.div_mul_cancel h]

/-- `Q` times the load, as a natural number. -/
def natLoad (G : Instance n) (Q : Nat) (v : Fin n) : Nat :=
  (List.finRange n).foldr (fun w s => (if G.adj v w = true then Q / G.period v w else 0) + s) 0

theorem foldr_finRange : ∀ (n : Nat) (f : Fin n → K) (c : K),
    (List.finRange n).foldr (fun i s => f i + s) c = sum n f + c
  | 0, _, c => by simp [sum, zero_add]
  | n + 1, f, c => by
    rw [List.finRange_succ_last, List.foldr_append, List.foldr_map,
      foldr_finRange n (fun i => f i.castSucc)]
    simp only [List.foldr, sum]
    ac_rfl

theorem num_foldr {α : Type} (g : α → Nat) (l : List α) :
    (num (l.foldr (fun a s => g a + s) 0) : K) = l.foldr (fun a s => num (g a) + s) 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr, num_add, ih]

/-- `Q` is a common multiple of the periods. -/
def Multiple (G : Instance n) (Q : Nat) : Prop :=
  0 < Q ∧ ∀ u v, G.adj u v = true → G.period u v ∣ Q

theorem num_natLoad {Q : Nat} (h : G.Multiple Q) (v : Fin n) :
    (num (G.natLoad Q v) : K) = num Q * G.load v := by
  unfold natLoad load
  rw [num_foldr, foldr_finRange, add_zero, mul_sum]
  refine sum_congr fun w => ?_
  by_cases e : G.adj v w = true
  · rw [if_pos e, if_pos e, num_div (G.period_pos v w e) (h.2 v w e)]
  · rw [if_neg e, if_neg e, num_zero, mul_zero]

theorem exists_multiple (G : Instance n) : ∃ Q, G.Multiple Q := by
  have key : ∀ l : List (Fin n × Fin n), ∃ Q, 0 < Q ∧
      ∀ u v, (u, v) ∈ l → G.adj u v = true → G.period u v ∣ Q := by
    intro l
    induction l with
    | nil => exact ⟨1, by decide, by simp⟩
    | cons e l ih =>
      obtain ⟨Q, Qp, hQ⟩ := ih
      by_cases a : G.adj e.1 e.2 = true
      · refine ⟨Q * G.period e.1 e.2, Nat.mul_pos Qp (G.period_pos _ _ a), fun u v h r => ?_⟩
        rcases List.mem_cons.1 h with h | h
        · rw [← h]; exact Nat.dvd_mul_left _ _
        · exact Nat.dvd_trans (hQ u v h r) (Nat.dvd_mul_right _ _)
      · refine ⟨Q, Qp, fun u v h r => ?_⟩
        rcases List.mem_cons.1 h with h | h
        · rw [← h] at a; exact (a r).elim
        · exact hQ u v h r
  obtain ⟨Q, Qp, h⟩ := key (pairs n)
  exact ⟨Q, Qp, fun u v => h u v (mem_pairs u v)⟩

/-- On a tree, the best score of any weighting is at least `Q / N`. -/
theorem IsTree.score_ge (T : G.IsTree) {Q N : Nat} (hQ : G.Multiple Q)
    (hN : ∀ v, G.natLoad Q v ≤ N) {z : Fin n → Fin n → K} {s : K} (hz : G.Weighting z)
    (hs : G.IsBestScore z s) : num Q ≤ num N * s := by
  obtain ⟨C, sym, size, dis⟩ := T.colours N (fun u v => Q / G.period u v)
    (fun u v => by show Q / G.period u v = Q / G.period v u; rw [G.period_symm]) (fun v l nd sub => by
      refine Nat.le_trans ?_ (hN v)
      apply Nat.le_of_not_lt
      intro lt
      refine num_lt (K := K) lt ?_
      have h1 : l.foldr (fun w s => Q / G.period v w + s) 0 =
          l.foldr (fun w s => (if G.adj v w = true then Q / G.period v w else 0) + s) 0 := by
        clear nd lt
        induction l with
        | nil => rfl
        | cons a l ih =>
          simp only [List.foldr, if_pos (sub a List.mem_cons_self)]
          rw [ih fun w hw => sub w (List.mem_cons_of_mem _ hw)]
      rw [h1, natLoad, num_foldr, num_foldr, foldr_finRange, add_zero]
      exact foldr_le_sum _ (fun i => num_nonneg _) l nd)
  let M : Nat → EdgeSet n := fun c u v => G.adj u v && C u v c
  have hM : ∀ c, G.Matching (M c) := by
    intro c
    refine ⟨fun u v => by simp only [M, G.adj_symm u v, sym u v], fun u v e => ?_, ?_⟩
    · simp only [M, Bool.and_eq_true] at e; exact e.1
    · intro v a b ha hb
      simp only [M, Bool.and_eq_true] at ha hb
      apply Classical.byContradiction
      intro ne
      exact dis v a b ha.1 hb.1 ne c ha.2 hb.2
  have term : ∀ u v, G.adj u v = true → 0 ≤ z u v * num (G.period u v) := fun u v e =>
    mul_nonneg _ _ (hz.nonneg u v e) (num_nonneg _)
  have each : ∀ c, G.score z (M c) ≤ s := by
    intro c
    obtain ⟨M', mx, sub⟩ := extend_maximal (hM c)
    refine le_trans _ _ _ ?_ (hs.2 M' mx)
    refine sum_le fun u => sum_le fun v => ?_
    by_cases e : u < v ∧ M c u v = true
    · rw [if_pos e, if_pos ⟨e.1, sub u v e.2⟩]; exact le_refl _
    · rw [if_neg e]
      by_cases e' : u < v ∧ M' u v = true
      · rw [if_pos e']; exact term u v (mx.1.sub u v e'.2)
      · rw [if_neg e']; exact le_refl _
  have total : sum N (fun c => G.score z (M c.val)) = num Q := by
    unfold score sumOver
    rw [sum_comm]
    have : ∀ u, (sum N fun c => sum n fun v =>
        if u < v ∧ M c.val u v = true then z u v * num (G.period u v) else 0) =
        num Q * sum n fun v => if u < v ∧ G.adj u v = true then z u v else 0 := by
      intro u
      rw [sum_comm, mul_sum]
      refine sum_congr fun v => ?_
      by_cases e : u < v ∧ G.adj u v = true
      · rw [if_pos e]
        have : ∀ c : Fin N, (if u < v ∧ M c.val u v = true then z u v * num (G.period u v) else 0) =
            if C u v c.val = true then z u v * num (G.period u v) else 0 := by
          intro c; simp only [M, e.1, e.2, true_and, Bool.true_and]
        rw [sum_congr this, sum_cnt, size u v e.2, num_div (G.period_pos u v e.2) (hQ.2 u v e.2)]
        have h := div_mul (1 : K) _ (num_ne (G.period_pos u v e.2))
        rw [mul_assoc, show 1 / num (G.period u v) * (z u v * num (G.period u v)) =
          (1 / num (G.period u v) * num (G.period u v)) * z u v by ac_rfl, h, one_mul]
      · rw [if_neg e, mul_zero]
        refine (sum_congr fun c => if_neg fun (h : u < v ∧ M c.val u v = true) =>
          e ⟨h.1, ?_⟩).trans (sum_zero N)
        have := h.2
        simp only [M, Bool.and_eq_true] at this
        exact this.1
    rw [sum_congr this, ← mul_sum]
    have := hz.total
    unfold sumOver at this
    rw [this, mul_one']
  have bound : sum N (fun c => G.score z (M c.val)) ≤ num N * s := by
    have h := sum_le fun c : Fin N => each c.val
    refine le_trans _ _ _ h (le_of_eq ?_)
    have := sum_cnt s (fun _ => true) N
    simp only [if_true] at this
    rw [this]
    congr 2
    have := cnt_not N fun _ => false
    rw [cnt_none] at this
    simpa using this
  rwa [total] at bound

theorem exists_max {n : Nat} (h : 0 < n) (f : Fin n → Nat) : ∃ a, ∀ b, f b ≤ f a := by
  have key : ∀ l : List (Fin n), l ≠ [] → ∃ a, ∀ b, b ∈ l → f b ≤ f a := by
    intro l
    induction l with
    | nil => intro h; exact (h rfl).elim
    | cons c l ih =>
      intro _
      by_cases e : l = []
      · subst e; exact ⟨c, fun b hb => by simp at hb; rw [hb]; exact Nat.le_refl _⟩
      · obtain ⟨a, ha⟩ := ih e
        by_cases le : f c ≤ f a
        · refine ⟨a, fun b hb => ?_⟩
          rcases List.mem_cons.1 hb with r | r
          · rw [r]; exact le
          · exact ha b r
        · refine ⟨c, fun b hb => ?_⟩
          rcases List.mem_cons.1 hb with r | r
          · rw [r]; exact Nat.le_refl _
          · have := ha b r; omega
  obtain ⟨a, ha⟩ := key (List.finRange n) (List.ne_nil_of_mem (mem_finRange ⟨0, h⟩))
  exact ⟨a, fun b => ha b (mem_finRange b)⟩

/-- On a tree, the largest load is the poly density. -/
theorem IsTree.density_of_max (T : G.IsTree) {a : Fin n}
    (ha : ∀ v, (G.load v : K) ≤ G.load a) : G.IsPolyDensity (G.load a : K) := by
  by_cases e : ∃ u v, G.adj u v = true
  · obtain ⟨u, v, e⟩ := e
    have Lp : (0 : K) < G.load a := lt_of_lt_of_le (load_pos e) (ha u)
    have ⟨b, hb⟩ : ∃ b, G.adj a b = true := by
      apply Classical.byContradiction
      intro h
      refine ne_of_lt Lp (load_isolated fun b => ?_).symm
      cases r : G.adj a b
      · rfl
      · exact (h ⟨b, r⟩).elim
    obtain ⟨z, w, best⟩ := star_weighting (K := K) hb
    refine .inl ⟨⟨u, v, e⟩, ⟨z, _, w, best, (one_div_one_div Lp).symm⟩, ?_⟩
    intro z s w best
    obtain ⟨Q, hQ⟩ := G.exists_multiple
    have Qp : (0 : K) < num Q := num_pos hQ.1
    have h := T.score_ge hQ (N := G.natLoad Q a) (fun v => by
      apply Nat.le_of_not_lt; intro lt
      refine num_lt (K := K) lt ?_
      rw [num_natLoad hQ, num_natLoad hQ]
      exact mul_le_mul_left (le_of_lt Qp) (ha v)) w best
    rw [num_natLoad hQ, mul_assoc] at h
    have h1 : 1 ≤ G.load a * s := by
      refine le_of_mul_le_mul_right Qp ?_
      rw [one_mul, mul_comm]; exact h
    have sp : 0 < s := by
      intro hs
      have := mul_le_mul_left (le_of_lt Lp) hs
      rw [mul_zero] at this
      exact zero_lt_one (le_trans _ _ _ h1 this)
    refine le_of_mul_le_mul_right sp ?_
    rw [div_mul _ _ (ne_of_lt sp).symm]
    exact h1
  · have none : ∀ u v, G.adj u v = false := by
      intro u v
      cases r : G.adj u v
      · rfl
      · exact (e ⟨u, v, r⟩).elim
    exact .inr ⟨none, load_isolated (none a)⟩

/-- `d = max_v L_v` on a tree. -/
theorem IsTree.density_iff (T : G.IsTree) (d : K) :
    G.IsPolyDensity d ↔ (∀ v, G.load v ≤ d) ∧ ∃ v, G.load v = d := by
  have back : ((∀ v, G.load v ≤ d) ∧ ∃ v, G.load v = d) → G.IsPolyDensity d := by
    rintro ⟨h, v, rfl⟩
    exact T.density_of_max h
  refine ⟨fun h => ⟨load_le_density h, ?_⟩, back⟩
  obtain ⟨Q, hQ⟩ := G.exists_multiple
  obtain ⟨a, ha⟩ := exists_max T.1 (G.natLoad Q)
  have ha' : ∀ v, (G.load v : K) ≤ G.load a := by
    intro v
    refine le_of_mul_le_mul_right (num_pos (K := K) hQ.1) ?_
    rw [mul_comm, ← num_natLoad hQ, mul_comm (G.load a), ← num_natLoad hQ]
    exact num_le (ha v)
  refine ⟨a, ?_⟩
  have h' := T.density_of_max ha'
  rcases h with ⟨e, ⟨z, s, w, b, r⟩, up⟩ | ⟨none, d0⟩
  · rcases h' with ⟨_, ⟨z', s', w', b', r'⟩, up'⟩ | ⟨none, _⟩
    · apply le_antisymm
      · rw [r']; exact up _ _ w' b'
      · rw [r]; exact up' _ _ w b
    · obtain ⟨u, v, e⟩ := e; rw [none] at e; cases e
  · rw [d0]; exact load_isolated (none a)

end Instance
end PolyDensity
