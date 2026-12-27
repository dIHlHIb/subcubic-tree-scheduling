/-!
# The definitions

Decision Poly Scheduling, poly density, trees, and the numbers used for weights.
Everything a reader needs in order to read the final statements in `Main.lean` is in this file.
-/
namespace PolyDensity

/-! ## The numbers

The density is a maximum over real weights. The Lean core library has no real numbers, so the
statements are proved for every ordered field `K`. The real numbers are one, and so are the
rational numbers (`Rational.lean` proves the latter). All the axioms are listed here. -/

/-- An ordered field. `a < b` means that `b ≤ a` is false. -/
class OrderedField (K : Type) extends Add K, Mul K, Zero K, Neg K, Div K, LE K where
  one : K
  add_assoc : ∀ a b c : K, a + b + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  add_zero : ∀ a : K, a + 0 = a
  add_neg : ∀ a : K, a + -a = 0
  mul_assoc : ∀ a b c : K, a * b * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_one : ∀ a : K, a * one = a
  div_mul : ∀ a b : K, b ≠ 0 → a / b * b = a
  mul_add : ∀ a b c : K, a * (b + c) = a * b + a * c
  zero_ne_one : (0 : K) ≠ one
  le_trans : ∀ a b c : K, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : K, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  add_le_add : ∀ a b c : K, a ≤ b → a + c ≤ b + c
  mul_nonneg : ∀ a b : K, 0 ≤ a → 0 ≤ b → 0 ≤ a * b

section
variable {K : Type} [OrderedField K]

instance : OfNat K 1 := ⟨OrderedField.one⟩
instance : LT K := ⟨fun a b => ¬ b ≤ a⟩

/-- The natural number `n` in `K`. -/
def num : Nat → K
  | 0 => 0
  | n + 1 => num n + 1

/-- The sum `f 0 + ... + f (n-1)`. -/
def sum : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => sum n (fun i => f i.castSucc) + f (Fin.last n)
end

/-! ## Decision Poly Scheduling -/

/-- An instance: a finite simple undirected graph on the vertices `0, ..., n-1`, with a positive
integer period on every edge. (`period u v` has no meaning if `u v` is not an edge.) -/
structure Instance (n : Nat) where
  adj : Fin n → Fin n → Bool
  adj_symm : ∀ u v, adj u v = adj v u
  adj_irrefl : ∀ v, adj v v = false
  period : Fin n → Fin n → Nat
  period_symm : ∀ u v, period u v = period v u
  period_pos : ∀ u v, adj u v = true → 0 < period u v

/-- A set of edges, given by its characteristic function. -/
abbrev EdgeSet (n : Nat) := Fin n → Fin n → Bool

namespace Instance
variable {n : Nat} (G : Instance n)

/-- `M` is a matching of `G`: a set of edges of `G` in which every vertex has at most one partner. -/
structure Matching (M : EdgeSet n) : Prop where
  symm : ∀ u v, M u v = M v u
  sub : ∀ u v, M u v = true → G.adj u v = true
  unique : ∀ v a b, M v a = true → M v b = true → a = b

/-- A schedule chooses a matching on each of the days 0, 1, 2, ... It is feasible if every edge
`u v` occurs at least once in every `period u v` consecutive days, also from the first day on. -/
structure Feasible (S : Nat → EdgeSet n) : Prop where
  matching : ∀ t, G.Matching (S t)
  window : ∀ u v, G.adj u v = true → ∀ t, ∃ i, i < G.period u v ∧ S (t + i) u v = true

/-- The instance has a feasible schedule. -/
def Schedulable : Prop := ∃ S, G.Feasible S

/-- The instance has a feasible schedule that repeats every `m` days. -/
def SchedulableEvery (m : Nat) : Prop := ∃ S, G.Feasible S ∧ ∀ t, S (t + m) = S t

/-! ## Poly density -/

/-- `M` is inclusion-maximal among the matchings of `G`. -/
def MaximalMatching (M : EdgeSet n) : Prop :=
  G.Matching M ∧ ∀ N, G.Matching N → (∀ u v, M u v = true → N u v = true) → N = M

section
variable {K : Type} [OrderedField K]

/-- The sum of `g u v` over the edges `u v` in `M`, each edge taken once, with `u < v`. -/
def sumOver (M : EdgeSet n) (g : Fin n → Fin n → K) : K :=
  sum n fun u => sum n fun v => if u < v ∧ M u v = true then g u v else 0

/-- `z` gives each edge a nonnegative weight, and the weights add up to one. -/
structure Weighting (z : Fin n → Fin n → K) : Prop where
  nonneg : ∀ u v, G.adj u v = true → 0 ≤ z u v
  total : sumOver G.adj z = 1

/-- The sum of `z_e f_e` over the edges `e` of `M`. -/
def score (z : Fin n → Fin n → K) (M : EdgeSet n) : K :=
  sumOver M fun u v => z u v * num (G.period u v)

/-- `s` is the maximum of `score z M` over the maximal matchings `M`. -/
def IsBestScore (z : Fin n → Fin n → K) (s : K) : Prop :=
  (∃ M, G.MaximalMatching M ∧ G.score z M = s) ∧ ∀ M, G.MaximalMatching M → G.score z M ≤ s

/-- `d` is the poly density of `G`:  `d = max_z 1 / max_M ∑_{e ∈ M} z_e f_e`, where `z` ranges over
the weightings and `M` over the maximal matchings. A graph without edges has density zero. -/
def IsPolyDensity (d : K) : Prop :=
  ((∃ u v, G.adj u v = true) ∧
    (∃ z s, G.Weighting z ∧ G.IsBestScore z s ∧ d = 1 / s) ∧
    ∀ z s, G.Weighting z → G.IsBestScore z s → 1 / s ≤ d) ∨
  ((∀ u v, G.adj u v = false) ∧ d = 0)
end

/-- The load `L_v`: the sum of `1 / period` over the edges at `v`. -/
def load {K : Type} [OrderedField K] (v : Fin n) : K :=
  sum n fun w => if G.adj v w = true then 1 / num (G.period v w) else 0

/-! ## Trees -/

/-- Consecutive entries of the list are adjacent. -/
def Chain : List (Fin n) → Prop
  | a :: b :: l => G.adj a b = true ∧ Chain (b :: l)
  | _ => True

/-- The list `l` is a simple path from `u` to `v`: its vertices are different, consecutive ones are
adjacent, the first is `u` and the last is `v`. -/
structure IsPath (u v : Fin n) (l : List (Fin n)) : Prop where
  nodup : l.Nodup
  chain : G.Chain l
  first : l.head? = some u
  last : l.getLast? = some v

/-- A tree: any two vertices are joined by exactly one simple path. -/
def IsTree : Prop := 0 < n ∧ ∀ u v, ∃ l, G.IsPath u v l ∧ ∀ l', G.IsPath u v l' → l' = l

/-- The number of neighbours of `v`. -/
def degree (v : Fin n) : Nat := (List.finRange n).countP fun w => G.adj v w

end Instance
end PolyDensity
