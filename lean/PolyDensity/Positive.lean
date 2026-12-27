import PolyDensity.Tree
import PolyDensity.Masks
/-!
# A schedule repeating every twelve days (Section 5)

Here the load condition is stated with the integer weights of the table.
-/
namespace PolyDensity
namespace Instance
variable {n : Nat} {G : Instance n}

/-- The labels `m` are right around `v`. -/
def Around (G : Instance n) (v : Fin n) (m : Fin n → Nat) : Prop :=
  (∀ w, G.adj v w = true → Good (G.period v w) (m w)) ∧
    ∀ a b, G.adj v a = true → G.adj v b = true → a ≠ b → m a &&& m b = 0

/-- At most three neighbours, no period one, and total weight below 350. -/
structure LightAt (G : Instance n) (v : Fin n) : Prop where
  deg : ∀ l : List (Fin n), l.Nodup → (∀ w, w ∈ l → G.adj v w = true) → l.length ≤ 3
  two : ∀ w, G.adj v w = true → 2 ≤ G.period v w
  light : ∀ l : List (Fin n), l.Nodup → (∀ w, w ∈ l → G.adj v w = true) →
    l.foldr (fun w s => weight (cls (G.period v w)) + s) 0 < 350

theorem LightAt.step {v : Fin n} (h : G.LightAt v) (u : Fin n) (x : Nat) (e : G.adj v u = true)
    (gx : Good (G.period v u) x) : ∃ m, G.Around v m ∧ m u = x := by
  let l := (List.finRange n).filter fun w => G.adj v w && decide (w ≠ u)
  have mem : ∀ w, w ∈ l ↔ G.adj v w = true ∧ w ≠ u := by
    intro w
    simp [l, List.mem_filter, mem_finRange]
  have nd : l.Nodup := (nodup_finRange n).filter _
  have nd' : (u :: l).Nodup := List.nodup_cons.2 ⟨fun hu => ((mem u).1 hu).2 rfl, nd⟩
  have sub : ∀ w, w ∈ u :: l → G.adj v w = true := by
    intro w hw
    rcases List.mem_cons.1 hw with h | h
    · rw [h]; exact e
    · exact ((mem w).1 h).1
  have len := h.deg _ nd' sub
  have li := h.light _ nd' sub
  have pu := h.two u e
  have w13 : weight (cls 13) = 0 := rfl
  have fin : ∀ (a b : Fin n) (y z : Nat), (∀ w, w ∈ l → w = a ∨ (w ≠ a ∧ w = b)) →
      (a ∈ l → Good (G.period v a) y) → (b ∈ l → Good (G.period v b) z) →
      x &&& y = 0 → x &&& z = 0 → y &&& z = 0 → ∃ m, G.Around v m ∧ m u = x := by
    intro a b y z hl ga gb xy xz yz
    have yx : y &&& x = 0 := by rw [Nat.and_comm]; exact xy
    have zx : z &&& x = 0 := by rw [Nat.and_comm]; exact xz
    have zy : z &&& y = 0 := by rw [Nat.and_comm]; exact yz
    have cases : ∀ w, G.adj v w = true → w = u ∨ (w ≠ u ∧ w = a) ∨ (w ≠ u ∧ w ≠ a ∧ w = b) := by
      intro w hw
      by_cases wu : w = u
      · exact .inl wu
      · rcases hl w ((mem w).2 ⟨hw, wu⟩) with r | r
        · exact .inr (.inl ⟨wu, r⟩)
        · exact .inr (.inr ⟨wu, r⟩)
    let m : Fin n → Nat := fun w => if w = u then x else if w = a then y else z
    have mu : m u = x := if_pos rfl
    have ma : ∀ w, w ≠ u → w = a → m w = y := fun w h h' => by
      simp only [m, if_neg h, if_pos h']
    have mb : ∀ w, w ≠ u → w ≠ a → m w = z := fun w h h' => by
      simp only [m, if_neg h, if_neg h']
    refine ⟨m, ⟨?_, ?_⟩, mu⟩
    · intro w hw
      rcases cases w hw with r | ⟨r, r'⟩ | ⟨r, r', r''⟩
      · rw [r, mu]; exact gx
      · rw [ma w r r', r']; exact ga (r' ▸ (mem w).2 ⟨hw, r⟩)
      · rw [mb w r r', r'']; exact gb (r'' ▸ (mem w).2 ⟨hw, r⟩)
    · intro c d hc hd ne
      rcases cases c hc with r | ⟨r, r'⟩ | ⟨r, r', r''⟩ <;>
        rcases cases d hd with q | ⟨q, q'⟩ | ⟨q, q', q''⟩
      · exact (ne (r.trans q.symm)).elim
      · rw [r, mu, ma d q q']; exact xy
      · rw [r, mu, mb d q q']; exact xz
      · rw [q, mu, ma c r r']; exact yx
      · exact (ne (r'.trans q'.symm)).elim
      · rw [ma c r r', mb d q q']; exact yz
      · rw [q, mu, mb c r r']; exact zx
      · rw [mb c r r', ma d q q']; exact zy
      · exact (ne (r''.trans q''.symm)).elim
  match hl : l, len, li with
  | [], _, li =>
    obtain ⟨y, z, _, _, xy, xz, yz⟩ := extend (q := 13) (r := 13) pu (by decide) (by decide)
      (by simp only [List.foldr] at li; omega) gx
    exact fin u u y z (by simp [hl]) (by simp [hl]) (by simp [hl]) xy xz yz
  | [a], _, li =>
    have ha : G.adj v a = true := sub a (by simp [hl])
    obtain ⟨y, z, gy, _, xy, xz, yz⟩ := extend (r := 13) pu (h.two a ha) (by decide)
      (by simp only [List.foldr] at li; omega) gx
    exact fin a u y z (by simp [hl]) (fun _ => gy)
      (fun hu => (((mem u).1 hu).2 rfl).elim) xy xz yz
  | [a, b], _, li =>
    have ha : G.adj v a = true := sub a (by simp [hl])
    have hb : G.adj v b = true := sub b (by simp [hl])
    obtain ⟨y, z, gy, gz, xy, xz, yz⟩ := extend pu (h.two a ha) (h.two b hb)
      (by simp only [List.foldr] at li; omega) gx
    refine fin a b y z ?_ (fun _ => gy) (fun _ => gz) xy xz yz
    intro w hw
    by_cases wa : w = a
    · exact .inl wa
    · simp [wa] at hw; exact .inr ⟨wa, hw⟩
  | _ :: _ :: _ :: _, len, _ => simp at len

theorem LightAt.start {v : Fin n} (h : G.LightAt v) : ∃ m, G.Around v m := by
  by_cases e : ∃ u, G.adj v u = true
  · obtain ⟨u, hu⟩ := e
    obtain ⟨x, gx⟩ := good_exists (h.two u hu)
    obtain ⟨m, hm, _⟩ := h.step u x hu gx
    exact ⟨m, hm⟩
  · exact ⟨fun _ => 0, fun w hw => (e ⟨w, hw⟩).elim, fun w _ hw => (e ⟨w, hw⟩).elim⟩

theorem schedule_of_light (T : G.IsTree) (h : ∀ v, G.LightAt v) : G.SchedulableEvery 12 := by
  obtain ⟨M, sym, loc⟩ := T.assign (fun u v x => Good (G.period u v) x) G.Around
    (fun u v x g => by show Good (G.period v u) x; rw [G.period_symm]; exact g)
    (fun v m m' e ⟨a, b⟩ => ⟨fun w hw => by rw [← e w hw]; exact a w hw,
      fun c d hc hd ne => by rw [← e c hc, ← e d hd]; exact b c d hc hd ne⟩)
    (fun v m w a hw => a.1 w hw) (fun v => (h v).start) (fun v u x e g => (h v).step u x e g)
  refine ⟨fun t u v => G.adj u v && (M u v).testBit (t % 12), ⟨fun t => ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro u v; simp only [G.adj_symm u v, sym u v]
  · intro u v e; simp only [Bool.and_eq_true] at e; exact e.1
  · intro v a b ha hb
    simp only [Bool.and_eq_true] at ha hb
    apply Classical.byContradiction
    intro ne
    exact disjoint_days ((loc v).2 a b ha.1 hb.1 ne) _ ha.2 hb.2
  · intro u v e t
    obtain ⟨i, hi, b⟩ := ((loc u).1 v e).window ((h u).two v e) t
    exact ⟨i, hi, by simp only [e, b, Bool.and_self]⟩
  · intro t
    funext u v
    simp only [Nat.add_mod_right]

end Instance
end PolyDensity
