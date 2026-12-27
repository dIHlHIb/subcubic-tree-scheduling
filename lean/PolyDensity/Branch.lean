/-!
# One branch: which days its outlet edge must take

The nine edges of a branch as functions of the day. `o` is the outlet (period 4), `m` the period-12
edge at the same fork, `p` the period-2 edge, `l` the period-3 edge, `s` the period-6 edge at the
center, and `l' p' o' m'` the other arm. Only the days 0 to 35 are used.
-/
namespace PolyDensity

/-- One arm: the fork carries `o`, `m`, `p`, the next vertex `p`, `l`. -/
structure Arm (o m p l : Nat → Bool) : Prop where
  om : ∀ t, t < 36 → o t = true → m t = true → False
  op : ∀ t, t < 36 → o t = true → p t = true → False
  mp : ∀ t, t < 36 → m t = true → p t = true → False
  pl : ∀ t, t < 36 → p t = true → l t = true → False
  wo : ∀ t, t + 4 ≤ 36 → o t = true ∨ o (t+1) = true ∨ o (t+2) = true ∨ o (t+3) = true
  wm : ∀ t, t + 12 ≤ 36 → ∃ i, i < 12 ∧ m (t+i) = true
  wp : ∀ t, t + 2 ≤ 36 → p t = true ∨ p (t+1) = true
  wl : ∀ t, t + 3 ≤ 36 → l t = true ∨ l (t+1) = true ∨ l (t+2) = true

/-- The center carries `l`, `l'` and `s`. -/
structure Center (l l' s : Nat → Bool) : Prop where
  ll : ∀ t, t < 36 → l t = true → l' t = true → False
  ls : ∀ t, t < 36 → l t = true → s t = true → False
  ls' : ∀ t, t < 36 → l' t = true → s t = true → False
  ws : ∀ t, t + 6 ≤ 36 → s t = true ∨ s (t+1) = true ∨ s (t+2) = true ∨ s (t+3) = true ∨
    s (t+4) = true ∨ s (t+5) = true

theorem Center.swap {l l' s} (h : Center l l' s) : Center l' l s :=
  ⟨fun t k a b => h.ll t k b a, h.ls', h.ls, h.ws⟩

section
variable {o m p l o' m' p' l' s : Nat → Bool}

/-- Between a 2-edge and a 3-edge one of them is in use on each of the days 1 to 34. -/
theorem Arm.complement (h : Arm o m p l) (t : Nat) (k : t ≤ 33) :
    p (t+1) = true ∨ l (t+1) = true := by
  rcases h.wp t (by omega) with h1 | h1
  · rcases h.wp (t+1) (by omega) with h2 | h2
    · exact .inl h2
    · rcases h.wl t (by omega) with h3 | h3 | h3
      · exact (h.pl t (by omega) h1 h3).elim
      · exact .inr h3
      · exact (h.pl (t+2) (by omega) h2 h3).elim
  · exact .inl h1

/-- What a mark on day `t+3` forces. -/
structure Forced (o l l' s : Nat → Bool) (t : Nat) : Prop where
  l1 : l (t+1) = true
  l3 : l (t+3) = true
  l5 : l (t+5) = true
  l2 : l' (t+2) = true
  l4 : l' (t+4) = true
  s0 : s t = true
  s6 : s (t+6) = true
  o1 : o (t+1) = true
  o5 : o (t+5) = true

theorem forced (h : Arm o m p l) (h' : Arm o' m' p' l') (c : Center l l' s) (t : Nat) (k : t ≤ 29)
    (hm : m (t+3) = true) : Forced o l l' s t := by
  have np3 : ¬ p (t+3) = true := h.mp _ (by omega) hm
  have no3 : ¬ o (t+3) = true := fun a => h.om _ (by omega) a hm
  have p2 : p (t+2) = true := (h.wp (t+2) (by omega)).resolve_right np3
  have p4 : p (t+4) = true := (h.wp (t+3) (by omega)).resolve_left np3
  have no2 : ¬ o (t+2) = true := fun a => h.op _ (by omega) a p2
  have no4 : ¬ o (t+4) = true := fun a => h.op _ (by omega) a p4
  have o1 : o (t+1) = true := by
    rcases h.wo (t+1) (by omega) with a | a | a | a
    · exact a
    · exact (no2 a).elim
    · exact (no3 a).elim
    · exact (no4 a).elim
  have o5 : o (t+5) = true := by
    rcases h.wo (t+2) (by omega) with a | a | a | a
    · exact (no2 a).elim
    · exact (no3 a).elim
    · exact (no4 a).elim
    · exact a
  have l3 : l (t+3) = true := (h.complement (t+2) (by omega)).resolve_left np3
  have l1 : l (t+1) = true := (h.complement t (by omega)).resolve_left (h.op _ (by omega) o1)
  have l5 : l (t+5) = true := (h.complement (t+4) (by omega)).resolve_left (h.op _ (by omega) o5)
  have n1 : ¬ l' (t+1) = true := c.ll _ (by omega) l1
  have n3 : ¬ l' (t+3) = true := c.ll _ (by omega) l3
  have n5 : ¬ l' (t+5) = true := c.ll _ (by omega) l5
  have l2 : l' (t+2) = true := by
    rcases h'.wl (t+1) (by omega) with a | a | a
    · exact (n1 a).elim
    · exact a
    · exact (n3 a).elim
  have l4 : l' (t+4) = true := by
    rcases h'.wl (t+3) (by omega) with a | a | a
    · exact (n3 a).elim
    · exact a
    · exact (n5 a).elim
  have q1 := c.ls _ (by omega) l1
  have q3 := c.ls _ (by omega) l3
  have q5 := c.ls _ (by omega) l5
  have q2 := c.ls' _ (by omega) l2
  have q4 := c.ls' _ (by omega) l4
  refine ⟨l1, l3, l5, l2, l4, ?_, ?_, o1, o5⟩
  · rcases c.ws t (by omega) with a | a | a | a | a | a
    · exact a
    · exact (q1 a).elim
    · exact (q2 a).elim
    · exact (q3 a).elim
    · exact (q4 a).elim
    · exact (q5 a).elim
  · rcases c.ws (t+1) (by omega) with a | a | a | a | a | a
    · exact (q1 a).elim
    · exact (q2 a).elim
    · exact (q3 a).elim
    · exact (q4 a).elim
    · exact (q5 a).elim
    · exact a

/-- No mark, on either arm, follows a mark by one to five days. -/
theorem spacing (h : Arm o m p l) (h' : Arm o' m' p' l') (c : Center l l' s) (t i : Nat)
    (k : t + i ≤ 29) (hm : m (t+3) = true) (i1 : 1 ≤ i) (i5 : i ≤ 5) :
    ¬ m (t+3+i) = true ∧ ¬ m' (t+3+i) = true := by
  have f := forced h h' c t (by omega) hm
  have key : ∀ {o l l' : Nat → Bool}, (∀ d, d < 36 → l d = true → s d = true → False) →
      (∀ d, d < 36 → l' d = true → s d = true → False) → Forced o l l' s (t+i) → False := by
    intro o l l' a b g
    have e := f.s6
    have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact a (t+6) (by omega) g.l5 e
    · exact b (t+6) (by omega) g.l4 e
    · exact a (t+6) (by omega) g.l3 e
    · exact b (t+6) (by omega) g.l2 e
    · exact a (t+6) (by omega) g.l1 e
  have r : t + 3 + i = t + i + 3 := by omega
  rw [r]
  exact ⟨fun a => key c.ls c.ls' (forced h h' c _ k a),
    fun a => key c.ls' c.ls (forced h' h c.swap _ k a)⟩

theorem not_same (h : Arm o m p l) (h' : Arm o' m' p' l') (c : Center l l' s) (t : Nat)
    (k : t ≤ 29) (hm : m (t+3) = true) : ¬ m' (t+3) = true :=
  fun a => c.ll (t+3) (by omega) (forced h h' c t k hm).l3 (forced h' h c.swap t k a).l3

/-- After a mark the other arm is marked six days later and the same arm twelve days later. -/
theorem next_marks (h : Arm o m p l) (h' : Arm o' m' p' l') (c : Center l l' s) (t : Nat)
    (k : t ≤ 17) (hm : m (t+3) = true) : m' (t+9) = true ∧ m (t+15) = true := by
  obtain ⟨j, hj, mj⟩ := h'.wm (t+3) (by omega)
  obtain ⟨i, hi, mi⟩ := h.wm (t+4) (by omega)
  have j6 : 6 ≤ j := by
    apply Classical.byContradiction; intro hlt
    by_cases j0 : j = 0
    · subst j0; exact not_same h h' c t (by omega) hm mj
    · exact (spacing h h' c t j (by omega) hm (by omega) (by omega)).2 mj
  have i5 : 5 ≤ i := by
    apply Classical.byContradiction; intro hlt
    have := (spacing h h' c t (i+1) (by omega) hm (by omega) (by omega)).1
    rw [show t + 3 + (i+1) = t + 4 + i by omega] at this
    exact this mi
  have ne : i + 1 ≠ j := by
    intro e
    have a : m (t + j + 3) = true := by rw [← mi]; congr 1; omega
    have b : m' (t + j + 3) = true := by rw [← mj]; congr 1; omega
    exact not_same h h' c _ (by omega) a b
  have g1 : ¬ i + 1 < j := by
    intro lt
    have a : m (t + i + 1 + 3) = true := by rw [← mi]; congr 1; omega
    have := (spacing h h' c (t+i+1) (j-(i+1)) (by omega) a (by omega) (by omega)).2
    rw [show t + i + 1 + 3 + (j-(i+1)) = t + 3 + j by omega] at this
    exact this mj
  have g2 : j + 6 ≤ i + 1 := by
    apply Classical.byContradiction; intro hlt
    have a : m' (t + j + 3) = true := by rw [← mj]; congr 1; omega
    have := (spacing h' h c.swap (t+j) (i+1-j) (by omega) a (by omega) (by omega)).2
    rw [show t + j + 3 + (i+1-j) = t + 4 + i by omega] at this
    exact this mi
  have ej : j = 6 := by omega
  have ei : i = 11 := by omega
  subst ej ei
  exact ⟨mj, mi⟩

/-- The days of the outlet in twelve days that start with a mark on its arm. -/
def outletDays (k : Nat) : Bool := k == 2 || k == 5 || k == 7 || k == 10

/-- A mark on day `t+3` determines the outlet on the days `t+1` to `t+23`, as far as day 31. -/
theorem outlet_around (h : Arm o m p l) (h' : Arm o' m' p' l') (c : Center l l' s) (t : Nat)
    (k : t ≤ 11) (hm : m (t+3) = true) (j : Nat) (hj : j < 23)
    (htj : t + j ≤ 30) :
    o (t+1+j) = outletDays ((j+10) % 12) := by
  obtain ⟨m6, m12⟩ := next_marks h h' c t (by omega) hm
  have m18 := (next_marks h' h c.swap (t+6) (by omega) m6).2
  have f0 := forced h h' c t (by omega) hm
  have f6 := forced h' h c.swap (t+6) (by omega) m6
  have f12 := forced h h' c (t+12) (by omega) m12
  have f18 := forced h' h c.swap (t+18) (by omega) m18
  have no : ∀ d, d ≤ 33 → l' (d+1) = true → o (d+1) = false := by
    intro d hd a
    cases e : o (d+1)
    · rfl
    · exact (c.ll _ (by omega) ((h.complement d hd).resolve_left (h.op _ (by omega) e)) a).elim
  have ns : ∀ d, d ≤ 33 → s (d+1) = true → o (d+1) = false := by
    intro d hd a
    cases e : o (d+1)
    · rfl
    · exact (c.ls _ (by omega) ((h.complement d hd).resolve_left (h.op _ (by omega) e)) a).elim
  have nm : ∀ d, d < 36 → m d = true → o d = false := by
    intro d hd a
    cases e : o d
    · rfl
    · exact (h.om d hd e a).elim
  have a1 : o (t+1) = true := f0.o1
  have a2 : o (t+2) = false := no (t+1) (by omega) f0.l2
  have a3 : o (t+3) = false := nm _ (by omega) hm
  have a4 : o (t+4) = false := no (t+3) (by omega) f0.l4
  have a5 : o (t+5) = true := f0.o5
  have a6 : o (t+6) = false := ns (t+5) (by omega) f0.s6
  have a7 : o (t+7) = false := no (t+6) (by omega) f6.l1
  have a9 : o (t+9) = false := no (t+8) (by omega) f6.l3
  have a11 : o (t+11) = false := no (t+10) (by omega) f6.l5
  have a12 : o (t+12) = false := ns (t+11) (by omega) f6.s6
  have a13 : o (t+13) = true := f12.o1
  have a14 : o (t+14) = false := no (t+13) (by omega) f12.l2
  have a15 : o (t+15) = false := nm _ (by omega) m12
  have a16 : o (t+16) = false := no (t+15) (by omega) f12.l4
  have a17 : o (t+17) = true := f12.o5
  have a18 : o (t+18) = false := ns (t+17) (by omega) f12.s6
  have a19 : o (t+19) = false := no (t+18) (by omega) f18.l1
  have a21 : o (t+21) = false := no (t+20) (by omega) f18.l3
  have a23 : o (t+23) = false := no (t+22) (by omega) f18.l5
  have a24 : t ≤ 9 → o (t+24) = false := fun k => ns (t+23) (by omega) f18.s6
  have a8 : o (t+8) = true := by
    have := h.wo (t+6) (by omega)
    simpa [Nat.add_assoc, a6, a7, a9] using this
  have a10 : o (t+10) = true := by
    have := h.wo (t+9) (by omega)
    simpa [Nat.add_assoc, a9, a11, a12] using this
  have a20 : o (t+20) = true := by
    have := h.wo (t+18) (by omega)
    simpa [Nat.add_assoc, a18, a19, a21] using this
  have a22 : t ≤ 9 → o (t+22) = true := by
    intro k
    have := h.wo (t+21) (by omega)
    simpa [Nat.add_assoc, a21, a23, a24 k] using this
  match j, hj with
  | 0, _ => exact a1
  | 1, _ => exact a2
  | 2, _ => exact a3
  | 3, _ => exact a4
  | 4, _ => exact a5
  | 5, _ => exact a6
  | 6, _ => exact a7
  | 7, _ => exact a8
  | 8, _ => exact a9
  | 9, _ => exact a10
  | 10, _ => exact a11
  | 11, _ => exact a12
  | 12, _ => exact a13
  | 13, _ => exact a14
  | 14, _ => exact a15
  | 15, _ => exact a16
  | 16, _ => exact a17
  | 17, _ => exact a18
  | 18, _ => exact a19
  | 19, _ => exact a20
  | 20, _ => exact a21
  | 21, _ => exact a22 (by omega)
  | 22, _ => exact a23
  | _ + 23, hj => omega

/-- The outlet of a branch uses, on the days 12 to 23, exactly the residues 2, 5, 7, 10 modulo 12
after some phase. -/
theorem outlet_residues (h : Arm o m p l) (h' : Arm o' m' p' l') (c : Center l l' s) :
    ∃ a, a < 12 ∧ ∀ i, i < 12 → o (12+i) = outletDays ((i + (21 - a)) % 12) := by
  obtain ⟨a, ha, ma⟩ := h.wm 3 (by omega)
  refine ⟨a, ha, fun i hi => ?_⟩
  rw [Nat.add_comm] at ma
  have := outlet_around h h' c a (by omega) ma (11 + i - a) (by omega) (by omega)
  rw [show a + 1 + (11 + i - a) = 12 + i by omega] at this
  rw [this]; congr 1; omega
end

theorem residue_shift : ∀ a, a < 12 → ∀ b, b < 12 →
    (∀ i, i < 12 → (outletDays ((i + (21 - a)) % 12) && outletDays ((i + (21 - b)) % 12)) = false) →
    (a + 1) % 12 = b ∨ (a + 6) % 12 = b ∨ (a + 11) % 12 = b := by decide

/-- Three outlets with these residues cannot avoid each other. -/
theorem no_three {o₁ o₂ o₃ : Nat → Bool}
    (h₁ : ∃ a, a < 12 ∧ ∀ i, i < 12 → o₁ (12+i) = outletDays ((i + (21 - a)) % 12))
    (h₂ : ∃ a, a < 12 ∧ ∀ i, i < 12 → o₂ (12+i) = outletDays ((i + (21 - a)) % 12))
    (h₃ : ∃ a, a < 12 ∧ ∀ i, i < 12 → o₃ (12+i) = outletDays ((i + (21 - a)) % 12))
    (d₁₂ : ∀ t, t < 36 → o₁ t = true → o₂ t = true → False)
    (d₁₃ : ∀ t, t < 36 → o₁ t = true → o₃ t = true → False)
    (d₂₃ : ∀ t, t < 36 → o₂ t = true → o₃ t = true → False) : False := by
  have key : ∀ {o o' : Nat → Bool} {a b : Nat}, a < 12 → b < 12 →
      (∀ i, i < 12 → o (12+i) = outletDays ((i + (21 - a)) % 12)) →
      (∀ i, i < 12 → o' (12+i) = outletDays ((i + (21 - b)) % 12)) →
      (∀ t, t < 36 → o t = true → o' t = true → False) →
      (a + 1) % 12 = b ∨ (a + 6) % 12 = b ∨ (a + 11) % 12 = b := by
    intro o o' a b ha hb hx hy hd
    refine residue_shift a ha b hb fun i hi => ?_
    rw [← hx i hi, ← hy i hi]
    have := hd (12+i) (by omega)
    cases x : o (12+i)
    · rfl
    · cases y : o' (12+i)
      · rfl
      · exact (this x y).elim
  obtain ⟨a, ha, xa⟩ := h₁
  obtain ⟨b, hb, xb⟩ := h₂
  obtain ⟨c, hc, xc⟩ := h₃
  have r₁ := key ha hb xa xb d₁₂
  have r₂ := key ha hc xa xc d₁₃
  have r₃ := key hb hc xb xc d₂₃
  omega

end PolyDensity
