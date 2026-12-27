import PolyDensity.Field
import PolyDensity.Tree
/-!
# The poly density is at least the load of every vertex

This holds for every graph (Section 2). Also: every matching is part of a maximal one.
-/
namespace PolyDensity
open OrderedField
namespace Instance
variable {n : Nat} {G : Instance n} {K : Type} [OrderedField K]

/-! ## Maximal matchings -/

def pairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u, v)

theorem mem_pairs (u v : Fin n) : (u, v) ∈ pairs n :=
  List.mem_flatMap.2 ⟨u, mem_finRange u, List.mem_map.2 ⟨v, mem_finRange v, rfl⟩⟩

theorem countP_lt {α : Type} (p q : α → Bool) (h : ∀ a, p a = true → q a = true) :
    ∀ l : List α, (∃ a, a ∈ l ∧ q a = true ∧ p a = false) → l.countP p < l.countP q
  | [], ⟨_, h, _⟩ => by simp at h
  | b :: l, ⟨a, m, qa, pa⟩ => by
    have mono : l.countP p ≤ l.countP q := List.countP_mono_left fun a _ => h a
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.1 m with e | e
    · subst e
      simp only [qa, pa, if_true]
      simp only [Bool.false_eq_true, if_false]
      omega
    · have := countP_lt p q h l ⟨a, e, qa, pa⟩
      have hb := h b
      cases pb : p b <;> cases qb : q b <;> simp_all <;> omega

theorem extend_maximal {M : EdgeSet n} (h : G.Matching M) :
    ∃ N, G.MaximalMatching N ∧ ∀ u v, M u v = true → N u v = true := by
  have key : ∀ k (M : EdgeSet n), G.Matching M →
      (pairs n).length ≤ (pairs n).countP (fun e => M e.1 e.2) + k →
      ∃ N, G.MaximalMatching N ∧ ∀ u v, M u v = true → N u v = true := by
    intro k
    induction k with
    | zero =>
      intro M h len
      refine ⟨M, ⟨h, fun N hN sub => ?_⟩, fun _ _ e => e⟩
      apply Classical.byContradiction
      intro ne
      have ⟨u, v, a, b⟩ : ∃ u v, N u v = true ∧ M u v = false := by
        apply Classical.byContradiction
        intro hn
        apply ne
        funext u v
        cases a : N u v <;> cases b : M u v
        · rfl
        · rw [sub u v b] at a; cases a
        · exact (hn ⟨u, v, a, b⟩).elim
        · rfl
      have := countP_lt (fun e => M e.1 e.2) (fun e => N e.1 e.2) (fun e => sub e.1 e.2) (pairs n)
        ⟨(u, v), mem_pairs u v, a, b⟩
      have : (pairs n).countP (fun e => N e.1 e.2) ≤ (pairs n).length := List.countP_le_length
      omega
    | succ k ih =>
      intro M h len
      by_cases mx : G.MaximalMatching M
      · exact ⟨M, mx, fun _ _ e => e⟩
      · have ⟨N, hN, sub, u, v, a, b⟩ : ∃ N, G.Matching N ∧ (∀ u v, M u v = true → N u v = true) ∧
            ∃ u v, N u v = true ∧ M u v = false := by
          apply Classical.byContradiction
          intro hn
          refine mx ⟨h, fun N hN sub => ?_⟩
          funext u v
          cases a : N u v <;> cases b : M u v
          · rfl
          · rw [sub u v b] at a; cases a
          · exact (hn ⟨N, hN, sub, u, v, a, b⟩).elim
          · rfl
        have := countP_lt (fun e => M e.1 e.2) (fun e => N e.1 e.2) (fun e => sub e.1 e.2) (pairs n)
          ⟨(u, v), mem_pairs u v, a, b⟩
        obtain ⟨N', h1, h2⟩ := ih N hN (by omega)
        exact ⟨N', h1, fun u v e => h2 u v (sub u v e)⟩
  exact key _ M h (Nat.le_add_left _ _)

/-- An edge alone is a matching. -/
theorem single_matching {a b : Fin n} (e : G.adj a b = true) :
    G.Matching fun u v => decide ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by
  have ne : a ≠ b := by
    intro h; subst h; rw [G.adj_irrefl] at e; cases e
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    apply decide_eq_decide.2
    constructor <;> (rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> simp [h, h'])
  · intro u v h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, h']; exact e
    · rw [h, h', G.adj_symm]; exact e
  · intro v x y hx hy
    simp only [decide_eq_true_eq] at hx hy
    rcases hx with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases hy with ⟨q, q'⟩ | ⟨q, q'⟩
    · rw [h', q']
    · exact (ne (h.symm.trans q)).elim
    · exact (ne (q.symm.trans h)).elim
    · rw [h', q']

/-! ## Sums over edge sets -/

theorem sumOver_congr {M : EdgeSet n} {g g' : Fin n → Fin n → K}
    (h : ∀ u v, M u v = true → g u v = g' u v) : sumOver M g = sumOver M g' := by
  refine sum_congr fun u => sum_congr fun v => ?_
  by_cases e : u < v ∧ M u v = true
  · rw [if_pos e, if_pos e, h u v e.2]
  · rw [if_neg e, if_neg e]

/-- A sum over edges, all terms being zero away from the vertex `a`. -/
theorem sumOver_star {M : EdgeSet n} (sym : ∀ u v, M u v = M v u) (irr : ∀ v, M v v = false)
    (a : Fin n) (g : Fin n → Fin n → K) (gs : ∀ u v, g u v = g v u)
    (g0 : ∀ u v, u ≠ a → v ≠ a → g u v = 0) :
    sumOver M g = sum n fun w => if M a w = true then g a w else 0 := by
  let A : Fin n → K := fun w => if a < w ∧ M a w = true then g a w else 0
  let B : Fin n → K := fun u => if u < a ∧ M u a = true then g u a else 0
  have h1 : ∀ u v, (if u < v ∧ M u v = true then g u v else 0) =
      (if u = a then A v else 0) + (if v = a then B u else 0) := by
    intro u v
    by_cases ua : u = a
    · subst ua
      by_cases va : v = u
      · subst va
        simp [A, B, zero_add]
      · simp [A, va, add_zero]
    · by_cases va : v = a
      · subst va
        simp [B, ua, zero_add]
      · simp [ua, va, g0 u v ua va, add_zero]
  have h2 : ∀ u, sum n (fun v => if u = a then A v else 0) = if u = a then sum n A else 0 := by
    intro u
    by_cases ua : u = a
    · simp only [if_pos ua]
    · simp only [if_neg ua]; exact sum_zero n
  have h3 : ∀ u, sum n (fun v => if v = a then B u else 0) = B u := fun u =>
    sum_single a fun _ => B u
  have h4 : sumOver M g = sum n A + sum n B := by
    unfold sumOver
    simp only [h1, sum_add, h2, h3]
    rw [sum_single a fun _ => sum n A]
  rw [h4, ← sum_add]
  refine sum_congr fun w => ?_
  simp only [A, B]
  by_cases m : M a w = true
  · have m' : M w a = true := by rw [sym]; exact m
    have ne : w ≠ a := by
      intro h; subst h; rw [irr] at m; cases m
    rcases Nat.lt_or_gt_of_ne (fun h => ne (Fin.ext h)) with lt | lt
    · have n1 : ¬ a < w := by simp only [Fin.lt_def]; omega
      have n2 : w < a := lt
      simp only [m, m', n1, n2, true_and, false_and, if_true, if_false, zero_add]
      exact gs w a
    · have n1 : a < w := lt
      have n2 : ¬ w < a := by simp only [Fin.lt_def]; omega
      simp only [m, m', n1, n2, true_and, false_and, if_true, if_false, add_zero]
  · have m' : ¬ M w a = true := by rw [sym]; exact m
    rw [if_neg fun h => m h.2, if_neg fun h => m' h.2, if_neg m, add_zero]

/-! ## The lower bound -/

theorem load_term_nonneg (v w : Fin n) :
    (0 : K) ≤ if G.adj v w = true then 1 / num (G.period v w) else 0 := by
  by_cases e : G.adj v w = true
  · rw [if_pos e]; exact le_of_lt (one_div_pos (num_pos (G.period_pos v w e)))
  · rw [if_neg e]; exact le_refl _

theorem load_pos {a b : Fin n} (e : G.adj a b = true) : (0 : K) < G.load a := by
  have := foldr_le_sum _ (G.load_term_nonneg (K := K) a) [b] (by simp)
  simp only [List.foldr, if_pos e, add_zero] at this
  exact lt_of_lt_of_le (one_div_pos (num_pos (G.period_pos a b e))) this

theorem load_isolated {a : Fin n} (h : ∀ b, G.adj a b = false) : (G.load a : K) = 0 := by
  exact (sum_congr fun w => if_neg (by rw [h w]; decide)).trans (sum_zero n)

/-- The weighting on the star at `a` that shows `density ≥ load a`. -/
theorem star_weighting {a b : Fin n} (e : G.adj a b = true) :
    ∃ z : Fin n → Fin n → K, G.Weighting z ∧ G.IsBestScore z (1 / G.load a) := by
  have Lp : (0 : K) < G.load a := load_pos e
  let c : K := 1 / G.load a
  have cp : 0 < c := one_div_pos Lp
  have cL : c * G.load a = 1 := div_mul 1 _ (ne_of_lt Lp).symm
  let z : Fin n → Fin n → K := fun u v =>
    if u = a ∨ v = a then c * (1 / num (G.period u v)) else 0
  have zs : ∀ u v, z u v = z v u := by
    intro u v
    simp only [z, G.period_symm u v, or_comm]
  have z0 : ∀ u v, u ≠ a → v ≠ a → z u v = 0 := by
    intro u v h h'
    simp only [z]; rw [if_neg]; rintro (r | r)
    · exact h r
    · exact h' r
  have za : ∀ v, z a v = c * (1 / num (G.period a v)) := fun v => if_pos (.inl rfl)
  have score_eq : ∀ M, G.Matching M →
      G.score z M = sum n fun w => if M a w = true then c else 0 := by
    intro M hM
    have irr : ∀ v, M v v = false := by
      intro v
      cases h : M v v
      · rfl
      · have := hM.sub v v h; rw [G.adj_irrefl] at this; cases this
    unfold score
    rw [sumOver_star hM.symm irr a]
    · refine sum_congr fun w => ?_
      by_cases m : M a w = true
      · rw [if_pos m, if_pos m, za, mul_assoc,
          div_mul _ _ (num_ne (G.period_pos a w (hM.sub a w m))), mul_one']
      · rw [if_neg m, if_neg m]
    · intro u v; rw [zs, G.period_symm]
    · intro u v h h'; rw [z0 u v h h', zero_mul]
  refine ⟨z, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro u v h
    simp only [z]
    by_cases r : u = a ∨ v = a
    · rw [if_pos r]
      exact le_of_lt (mul_pos cp (one_div_pos (num_pos (G.period_pos u v h))))
    · rw [if_neg r]; exact le_refl _
  · rw [sumOver_star G.adj_symm G.adj_irrefl a z zs z0, ← cL]
    unfold load
    rw [mul_sum]
    refine sum_congr fun w => ?_
    by_cases m : G.adj a w = true
    · rw [if_pos m, if_pos m, za]
    · rw [if_neg m, if_neg m, mul_zero]
  · obtain ⟨M, hM, sub⟩ := extend_maximal (single_matching e)
    refine ⟨M, hM, ?_⟩
    have mb : M a b = true := sub a b (by simp)
    rw [score_eq M hM.1]
    have : (fun w => if M a w = true then c else 0) = fun w => if w = b then c else 0 := by
      funext w
      by_cases h : M a w = true
      · rw [if_pos h, if_pos (hM.1.unique a w b h mb)]
      · rw [if_neg h, if_neg fun (r : w = b) => h (r ▸ mb)]
    rw [this, sum_single b fun _ => c]
  · intro M hM
    rw [score_eq M hM.1]
    exact sum_one_le c (le_of_lt cp) (fun w => M a w) (hM.1.unique a)

/-- Every graph: the load of each vertex is at most the poly density. -/
theorem load_le_density {d : K} (h : G.IsPolyDensity d) (v : Fin n) : G.load v ≤ d := by
  rcases h with ⟨⟨a, b, e⟩, _, up⟩ | ⟨none, d0⟩
  · have key : ∀ a b, G.adj a b = true → G.load a ≤ d := by
      intro a b e
      obtain ⟨z, w, best⟩ := star_weighting (K := K) e
      have := up z _ w best
      rwa [one_div_one_div (load_pos e)] at this
    by_cases r : ∃ w, G.adj v w = true
    · obtain ⟨w, hw⟩ := r; exact key v w hw
    · rw [load_isolated fun w => by
        cases h : G.adj v w
        · rfl
        · exact (r ⟨w, h⟩).elim]
      exact le_trans _ _ _ (le_of_lt (load_pos e)) (key a b e)
  · rw [d0, load_isolated fun w => none v w]; exact le_refl _

end Instance
end PolyDensity
