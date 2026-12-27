import PolyDensity.Defs
/-!
# Trees

Two facts. `IsTree.assign`: labels can be put on the edges of a tree one vertex at a time, if at each
vertex any allowed label on one edge extends to the other edges there. `isTree_of_parent`: a graph
given by a parent function is a tree.
-/
namespace PolyDensity

theorem mem_finRange {n : Nat} (i : Fin n) : i ∈ List.finRange n :=
  List.mem_ofFn.2 ⟨i, rfl⟩

theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj lt e
  simp at e
  omega

theorem nodup_reverse {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup :=
  List.pairwise_reverse.2 (h.imp fun h e => h e.symm)

theorem nodup_length_le {α : Type} [DecidableEq α] : ∀ (l l' : List α), l.Nodup →
    (∀ x, x ∈ l → x ∈ l') → l.length ≤ l'.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, l', h, hs => by
    have ha : a ∈ l' := hs a List.mem_cons_self
    have hn := List.nodup_cons.1 h
    have ih := nodup_length_le l (l'.erase a) hn.2 fun x hx => by
      have hne : x ≠ a := fun e => hn.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hs x (List.mem_cons_of_mem _ hx))
    have := List.length_erase_of_mem ha
    have : 0 < l'.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

namespace Instance
variable {n : Nat} {G : Instance n}

theorem chain_tail {a : Fin n} {l : List (Fin n)} (h : G.Chain (a :: l)) : G.Chain l := by
  cases l with
  | nil => trivial
  | cons b l => exact h.2

theorem chain_snoc : ∀ (l : List (Fin n)) (u v : Fin n), G.Chain l → l.getLast? = some u →
    G.adj u v = true → G.Chain (l ++ [v])
  | [], _, _, _, h, _ => by simp at h
  | [a], u, v, _, h, e => by simp at h; subst h; exact ⟨e, trivial⟩
  | a :: b :: l, u, v, c, h, e =>
    ⟨c.1, chain_snoc (b :: l) u v c.2 (by simpa [List.getLast?_cons_cons] using h) e⟩

theorem chain_reverse : ∀ l : List (Fin n), G.Chain l → G.Chain l.reverse
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, h => by
    rw [List.reverse_cons]
    refine chain_snoc _ b a (chain_reverse (b :: l) h.2) (by simp) ?_
    rw [G.adj_symm]; exact h.1

theorem IsPath.reverse {u v : Fin n} {l} (h : G.IsPath u v l) : G.IsPath v u l.reverse :=
  ⟨nodup_reverse h.nodup, chain_reverse l h.chain,
    by rw [List.head?_reverse]; exact h.last, by rw [List.getLast?_reverse]; exact h.first⟩

theorem isPath_single (u : Fin n) : G.IsPath u u [u] := ⟨by simp, trivial, rfl, rfl⟩

theorem IsPath.cons {a u v : Fin n} {l} (h : G.IsPath u v l) (e : G.adj a u = true) (ha : a ∉ l) :
    G.IsPath a v (a :: l) := by
  cases l with
  | nil => have := h.first; simp at this
  | cons b l =>
    have hb : b = u := by have := h.first; simpa using this
    subst hb
    exact ⟨List.nodup_cons.2 ⟨ha, h.nodup⟩, ⟨e, h.chain⟩, rfl,
      by rw [List.getLast?_cons_cons]; exact h.last⟩

theorem crossing (P : Fin n → Prop) : ∀ (l : List (Fin n)) (u v : Fin n), G.Chain l →
    l.head? = some u → l.getLast? = some v → P u → ¬ P v →
    ∃ a b, P a ∧ ¬ P b ∧ G.adj a b = true
  | [], _, _, _, h, _, _, _ => by simp at h
  | [a], u, v, _, h, h', p, q => by simp at h h'; subst h; subst h'; exact (q p).elim
  | a :: b :: l, u, v, c, h, h', p, q => by
    have : a = u := by simpa using h
    subst this
    by_cases hb : P b
    · exact crossing P (b :: l) b v c.2 rfl (by simpa [List.getLast?_cons_cons] using h') hb q
    · exact ⟨a, b, p, hb, c.1⟩

/-- Any two members of `S` are joined by a path inside `S`. -/
def Joined (G : Instance n) (S : List (Fin n)) : Prop :=
  ∀ u v, u ∈ S → v ∈ S → ∃ l, G.IsPath u v l ∧ ∀ x, x ∈ l → x ∈ S

theorem IsTree.one_back (T : G.IsTree) {S : List (Fin n)} (hS : G.Joined S) {u w v : Fin n}
    (hu : u ∈ S) (hw : w ∈ S) (hv : v ∉ S) (eu : G.adj v u = true) (ew : G.adj v w = true) :
    w = u := by
  obtain ⟨l, hl, inS⟩ := hS u w hu hw
  obtain ⟨p, _, uniq⟩ := T.2 v w
  have vl : v ∉ l := fun h => hv (inS v h)
  have h1 := uniq _ (hl.cons eu vl)
  have vw : v ∉ [w] := fun h => by simp at h; subst h; exact hv hw
  have h2 := uniq _ ((isPath_single w).cons ew vw)
  have : l = [w] := by have := h1.trans h2.symm; simpa using this
  have := hl.first
  subst l
  simpa using this

theorem Joined.insert {S : List (Fin n)} (hS : G.Joined S) {u v : Fin n}
    (hu : u ∈ S) (hv : v ∉ S) (eu : G.adj v u = true) : G.Joined (v :: S) := by
  have key : ∀ w, w ∈ S → ∃ l, G.IsPath v w l ∧ ∀ x, x ∈ l → x ∈ v :: S := by
    intro w hw
    obtain ⟨l, hl, inS⟩ := hS u w hu hw
    refine ⟨v :: l, hl.cons eu fun h => hv (inS v h), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with h | h
    · subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (inS x h)
  intro a b ha hb
  rcases List.mem_cons.1 ha with h | h
  · subst h
    rcases List.mem_cons.1 hb with h' | h'
    · subst h'; exact ⟨[b], isPath_single b, fun x hx => by simp at hx; subst hx; exact List.mem_cons_self⟩
    · exact key b h'
  · rcases List.mem_cons.1 hb with h' | h'
    · subst h'
      obtain ⟨l, hl, i⟩ := key a h
      exact ⟨l.reverse, hl.reverse, fun x hx => i x (List.mem_reverse.1 hx)⟩
    · obtain ⟨l, hl, i⟩ := hS a b h h'
      exact ⟨l, hl, fun x hx => List.mem_cons_of_mem _ (i x hx)⟩

/-- Labels on the edges of a tree, one vertex at a time. `loc v m` says that the labels `m w` on the
edges `v w` are as wanted around `v`. -/
theorem IsTree.assign (T : G.IsTree) {X : Type} [Inhabited X] (allowed : Fin n → Fin n → X → Prop)
    (loc : Fin n → (Fin n → X) → Prop)
    (asymm : ∀ u v x, allowed u v x → allowed v u x)
    (congr : ∀ v m m', (∀ w, G.adj v w = true → m w = m' w) → loc v m → loc v m')
    (out : ∀ v m w, loc v m → G.adj v w = true → allowed v w (m w))
    (start : ∀ v, ∃ m, loc v m)
    (step : ∀ v u x, G.adj v u = true → allowed v u x → ∃ m, loc v m ∧ m u = x) :
    ∃ M : Fin n → Fin n → X, (∀ u v, M u v = M v u) ∧ ∀ v, loc v (M v) := by
  have grow : ∀ k, k < n → ∃ (S : List (Fin n)) (M : Fin n → Fin n → X), S.Nodup ∧
      S.length = k + 1 ∧ G.Joined S ∧ (∀ u v, M u v = M v u) ∧ ∀ v, v ∈ S → loc v (M v) := by
    intro k
    induction k with
    | zero =>
      intro hn
      let r : Fin n := ⟨0, hn⟩
      obtain ⟨m, hm⟩ := start r
      refine ⟨[r], fun a b => if a = r then m b else if b = r then m a else default, by simp, rfl,
        ?_, ?_, ?_⟩
      · intro u v hu hv
        simp at hu hv
        subst hu; subst hv
        exact ⟨[r], isPath_single r, fun x hx => hx⟩
      · intro u v
        by_cases hu : u = r <;> by_cases hv : v = r <;> simp [hu, hv]
      · intro v hv
        simp at hv
        subst hv
        simpa using hm
    | succ k ih =>
      intro hk
      obtain ⟨S, M, nd, len, join, sym, good⟩ := ih (by omega)
      have ⟨x, hx⟩ : ∃ x, x ∉ S := by
        apply Classical.byContradiction
        intro h
        have := nodup_length_le (List.finRange n) S (nodup_finRange n) fun x _ =>
          Classical.byContradiction fun hx => h ⟨x, hx⟩
        rw [List.length_finRange] at this
        omega
      have ⟨s, hs⟩ : ∃ s, s ∈ S := by
        cases S with
        | nil => simp at len
        | cons a S => exact ⟨a, List.mem_cons_self⟩
      obtain ⟨l, hl, _⟩ := T.2 s x
      obtain ⟨u, v, hu, hv, euv⟩ := crossing (· ∈ S) l s x hl.chain hl.first hl.last hs hx
      have evu : G.adj v u = true := by rw [G.adj_symm]; exact euv
      obtain ⟨m, lm, mu⟩ := step v u (M u v) evu (asymm _ _ _ (out u _ v (good u hu) euv))
      refine ⟨v :: S, fun a b => if a = v then m b else if b = v then m a else M a b,
        List.nodup_cons.2 ⟨hv, nd⟩, by simp [len], join.insert hu hv evu, ?_, ?_⟩
      · intro a b
        by_cases ha : a = v <;> by_cases hb : b = v <;> simp [ha, hb, sym a b]
      · intro w hw
        rcases List.mem_cons.1 hw with h | h
        · subst h; simpa using lm
        · have wv : w ≠ v := fun e => hv (e ▸ h)
          refine congr w _ _ (fun b hb => ?_) (good w h)
          simp only [if_neg wv]
          by_cases hbv : b = v
          · subst hbv
            have : w = u := T.one_back join hu h hv evu (by rw [G.adj_symm]; exact hb)
            subst this
            simp [mu]
          · simp [hbv]
  have hn := T.1
  obtain ⟨S, M, nd, len, _, sym, good⟩ := grow (n-1) (by omega)
  refine ⟨M, sym, fun v => good v ?_⟩
  apply Classical.byContradiction
  intro hv
  have := nodup_length_le (v :: S) (List.finRange n) (List.nodup_cons.2 ⟨hv, nd⟩)
    fun x _ => mem_finRange x
  rw [List.length_finRange, List.length_cons] at this
  omega

/-! ## Graphs given by a parent function -/

/-- `par` is a parent function with depth `dep` for the graph, and only one vertex has depth 0. -/
structure Rooted (G : Instance n) (par : Fin n → Fin n) (dep : Fin n → Nat) : Prop where
  edge : ∀ u v, G.adj u v = true → (dep u = dep v + 1 ∧ par u = v) ∨ (dep v = dep u + 1 ∧ par v = u)
  up : ∀ u, dep u ≠ 0 → G.adj u (par u) = true ∧ dep u = dep (par u) + 1
  root : ∀ u v, dep u = 0 → dep v = 0 → u = v

variable {par : Fin n → Fin n} {dep : Fin n → Nat}

theorem Rooted.descend (R : G.Rooted par dep) : ∀ (l : List (Fin n)) (u x v : Fin n),
    G.Chain (u :: x :: l) → (u :: x :: l).Nodup → dep x = dep u + 1 → par x = u →
    (x :: l).getLast? = some v → dep u < dep v
  | [], u, x, v, _, _, d, _, h => by simp at h; subst h; omega
  | y :: l, u, x, v, c, nd, d, p, h => by
    have uy : u ≠ y := by
      intro e; subst e
      simp at nd
    rcases R.edge x y c.2.1 with ⟨_, e⟩ | ⟨e, e'⟩
    · exact (uy (p.symm.trans e)).elim
    · have := R.descend l x y v c.2 (List.nodup_cons.1 nd).2 e e'
        (by simpa [List.getLast?_cons_cons] using h)
      omega

theorem Rooted.first_step (R : G.Rooted par dep) {u v : Fin n} {l} (h : G.IsPath u v l) (ne : u ≠ v)
    (d : dep v ≤ dep u) : ∃ l', l = u :: l' ∧ G.IsPath (par u) v l' := by
  obtain ⟨nd, c, f, la⟩ := h
  match l, nd, c, f, la with
  | [], _, _, f, _ => simp at f
  | [a], _, _, f, la => simp at f la; exact (ne (f.symm.trans la)).elim
  | a :: x :: l, nd, c, f, la =>
    have : a = u := by simpa using f
    subst this
    rw [List.getLast?_cons_cons] at la
    refine ⟨x :: l, rfl, ?_⟩
    rcases R.edge a x c.1 with ⟨_, e⟩ | ⟨e, e'⟩
    · rw [e]; exact ⟨(List.nodup_cons.1 nd).2, c.2, rfl, la⟩
    · have := R.descend l a x v c nd e e' la
      omega

theorem isPath_self {u : Fin n} {l} (h : G.IsPath u u l) : l = [u] := by
  obtain ⟨nd, _, f, la⟩ := h
  match l, nd, f, la with
  | [], _, f, _ => simp at f
  | [a], _, f, _ => simp at f; rw [f]
  | a :: x :: l, nd, f, la =>
    have : a = u := by simpa using f
    subst this
    rw [List.getLast?_cons_cons] at la
    exact ((List.nodup_cons.1 nd).1 (List.mem_of_getLast? la)).elim

theorem Rooted.exists_path (R : G.Rooted par dep) : ∀ (k : Nat) (u v : Fin n), dep u + dep v ≤ k →
    ∃ l, G.IsPath u v l ∧ ∀ x, x ∈ l → x = u ∨ x = v ∨ dep x < dep u ∨ dep x < dep v := by
  intro k
  induction k with
  | zero =>
    intro u v h
    have : u = v := R.root u v (by omega) (by omega)
    subst this
    exact ⟨[u], isPath_single u, fun x hx => by simp at hx; exact .inl hx⟩
  | succ k ih =>
    have wlog : ∀ u v : Fin n, dep v ≤ dep u → dep u + dep v ≤ k + 1 →
        ∃ l, G.IsPath u v l ∧ ∀ x, x ∈ l → x = u ∨ x = v ∨ dep x < dep u ∨ dep x < dep v := by
      intro u v le h
      by_cases e : u = v
      · subst e
        exact ⟨[u], isPath_single u, fun x hx => by simp at hx; exact .inl hx⟩
      · have d0 : dep u ≠ 0 := fun h0 => e (R.root u v h0 (by omega))
        obtain ⟨a, d⟩ := R.up u d0
        obtain ⟨l, hl, hx⟩ := ih (par u) v (by omega)
        refine ⟨u :: l, hl.cons a fun hu => ?_, fun x h => ?_⟩
        · rcases hx u hu with h | h | h | h
          · have := congrArg dep h; omega
          · exact e h
          · omega
          · omega
        · rcases List.mem_cons.1 h with h | h
          · exact .inl h
          · rcases hx x h with h | h | h | h
            · have := congrArg dep h; omega
            · exact .inr (.inl h)
            · omega
            · omega
    intro u v h
    by_cases le : dep v ≤ dep u
    · exact wlog u v le h
    · obtain ⟨l, hl, hx⟩ := wlog v u (by omega) (by omega)
      exact ⟨l.reverse, hl.reverse, fun x h => by
        rcases hx x (List.mem_reverse.1 h) with h | h | h | h <;> simp [h]⟩

theorem Rooted.path_unique (R : G.Rooted par dep) : ∀ (k : Nat) (u v : Fin n) (l l' : List (Fin n)),
    dep u + dep v ≤ k → G.IsPath u v l → G.IsPath u v l' → l = l' := by
  intro k
  induction k with
  | zero =>
    intro u v l l' h hl hl'
    have : u = v := R.root u v (by omega) (by omega)
    subst this
    rw [isPath_self hl, isPath_self hl']
  | succ k ih =>
    have wlog : ∀ (u v : Fin n) (l l' : List (Fin n)), dep v ≤ dep u → dep u + dep v ≤ k + 1 →
        G.IsPath u v l → G.IsPath u v l' → l = l' := by
      intro u v l l' le h hl hl'
      by_cases e : u = v
      · subst e
        rw [isPath_self hl, isPath_self hl']
      · have d0 : dep u ≠ 0 := fun h0 => e (R.root u v h0 (by omega))
        have d := (R.up u d0).2
        obtain ⟨a, rfl, ha⟩ := R.first_step hl e le
        obtain ⟨b, rfl, hb⟩ := R.first_step hl' e le
        rw [ih (par u) v a b (by omega) ha hb]
    intro u v l l' h hl hl'
    by_cases le : dep v ≤ dep u
    · exact wlog u v l l' le h hl hl'
    · have := wlog v u _ _ (by omega) (by omega) hl.reverse hl'.reverse
      simpa using congrArg List.reverse this

theorem isTree_of_parent (hn : 0 < n) (R : G.Rooted par dep) : G.IsTree := by
  refine ⟨hn, fun u v => ?_⟩
  obtain ⟨l, hl, _⟩ := R.exists_path _ u v (Nat.le_refl _)
  exact ⟨l, hl, fun l' hl' => R.path_unique _ u v l' l (Nat.le_refl _) hl' hl⟩

end Instance
end PolyDensity
