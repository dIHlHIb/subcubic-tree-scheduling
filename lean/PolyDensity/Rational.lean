import PolyDensity.Defs
/-!
# The rational numbers are an ordered field

So the class `OrderedField` in the statements is not empty. Fractions `n / d` with `d > 0`, up to
equality of fractions.
-/
namespace PolyDensity

structure Frac where
  n : Int
  d : Int
  pos : 0 < d

namespace Frac

def Eqv (x y : Frac) : Prop := x.n * y.d = y.n * x.d

theorem ne (x : Frac) : x.d ≠ 0 := Int.ne_of_gt x.pos

theorem Eqv.trans {x y z : Frac} (h : Eqv x y) (h' : Eqv y z) : Eqv x z := by
  unfold Eqv at *
  refine Int.eq_of_mul_eq_mul_right y.ne ?_
  calc x.n * z.d * y.d = (x.n * y.d) * z.d := by ac_rfl
    _ = (y.n * z.d) * x.d := by rw [h]; ac_rfl
    _ = z.n * x.d * y.d := by rw [h']; ac_rfl

instance setoid : Setoid Frac := ⟨Eqv, fun _ => rfl, fun h => Eq.symm h, Eqv.trans⟩

def add (x y : Frac) : Frac := ⟨x.n * y.d + y.n * x.d, x.d * y.d, Int.mul_pos x.pos y.pos⟩
def mul (x y : Frac) : Frac := ⟨x.n * y.n, x.d * y.d, Int.mul_pos x.pos y.pos⟩
def neg (x : Frac) : Frac := ⟨-x.n, x.d, x.pos⟩
def int (a : Int) : Frac := ⟨a, 1, by decide⟩

/-- `n / d` inverted is `(n d) / (n n)`, and zero for zero. -/
def inv (x : Frac) : Frac :=
  if h : x.n = 0 then int 0
  else ⟨x.n * x.d, x.n * x.n, by
    rcases Int.lt_or_gt_of_ne h with h | h
    · exact Int.mul_pos_of_neg_of_neg h h
    · exact Int.mul_pos h h⟩

def Le (x y : Frac) : Prop := x.n * y.d ≤ y.n * x.d

theorem add_eqv {x x' y y' : Frac} (h : Eqv x x') (h' : Eqv y y') : Eqv (add x y) (add x' y') := by
  unfold Eqv at *
  show (x.n * y.d + y.n * x.d) * (x'.d * y'.d) = (x'.n * y'.d + y'.n * x'.d) * (x.d * y.d)
  rw [Int.add_mul, Int.add_mul]
  congr 1
  · calc _ = (x.n * x'.d) * (y.d * y'.d) := by ac_rfl
      _ = _ := by rw [h]; ac_rfl
  · calc _ = (y.n * y'.d) * (x.d * x'.d) := by ac_rfl
      _ = _ := by rw [h']; ac_rfl

theorem mul_eqv {x x' y y' : Frac} (h : Eqv x x') (h' : Eqv y y') : Eqv (mul x y) (mul x' y') := by
  unfold Eqv at *
  show (x.n * y.n) * (x'.d * y'.d) = (x'.n * y'.n) * (x.d * y.d)
  calc _ = (x.n * x'.d) * (y.n * y'.d) := by ac_rfl
    _ = _ := by rw [h, h']; ac_rfl

theorem neg_eqv {x x' : Frac} (h : Eqv x x') : Eqv (neg x) (neg x') := by
  unfold Eqv at *
  show -x.n * x'.d = -x'.n * x.d
  rw [Int.neg_mul, Int.neg_mul, h]

theorem zero_iff {x x' : Frac} (h : Eqv x x') (h0 : x.n = 0) : x'.n = 0 := by
  unfold Eqv at h
  rw [h0, Int.zero_mul] at h
  exact (Int.mul_eq_zero.1 h.symm).resolve_right x.ne

theorem inv_eqv {x x' : Frac} (h : Eqv x x') : Eqv (inv x) (inv x') := by
  by_cases h0 : x.n = 0
  · have h1 := zero_iff h h0
    unfold inv; rw [dif_pos h0, dif_pos h1]; exact rfl
  · have h1 : ¬ x'.n = 0 := fun e => h0 (zero_iff (Eq.symm h) e)
    unfold inv; rw [dif_neg h0, dif_neg h1]
    unfold Eqv at *
    show (x.n * x.d) * (x'.n * x'.n) = (x'.n * x'.d) * (x.n * x.n)
    calc _ = (x'.n * x.d) * (x.n * x'.n) := by ac_rfl
      _ = _ := by rw [← h]; ac_rfl

theorem le_eqv {x x' y y' : Frac} (h : Eqv x x') (h' : Eqv y y') (l : Le x y) : Le x' y' := by
  unfold Eqv Le at *
  refine Int.le_of_mul_le_mul_right ?_ (Int.mul_pos x.pos y.pos)
  have := Int.mul_le_mul_of_nonneg_right l (Int.le_of_lt (Int.mul_pos x'.pos y'.pos))
  calc x'.n * y'.d * (x.d * y.d) = (x'.n * x.d) * (y.d * y'.d) := by ac_rfl
    _ = x.n * y.d * (x'.d * y'.d) := by rw [← h]; ac_rfl
    _ ≤ y.n * x.d * (x'.d * y'.d) := this
    _ = (y.n * y'.d) * (x.d * x'.d) := by ac_rfl
    _ = y'.n * x'.d * (x.d * y.d) := by rw [h']; ac_rfl

end Frac

/-- The rational numbers. -/
def Rational : Type := Quotient Frac.setoid

namespace Rational
open Frac

def mk (x : Frac) : Rational := Quotient.mk _ x

theorem sound {x y : Frac} (h : x.n * y.d = y.n * x.d) : mk x = mk y := Quotient.sound h

def add : Rational → Rational → Rational :=
  Quotient.lift₂ (fun x y => mk (Frac.add x y)) fun _ _ _ _ h h' => Quotient.sound (add_eqv h h')
def mul : Rational → Rational → Rational :=
  Quotient.lift₂ (fun x y => mk (Frac.mul x y)) fun _ _ _ _ h h' => Quotient.sound (mul_eqv h h')
def neg : Rational → Rational :=
  Quotient.lift (fun x => mk (Frac.neg x)) fun _ _ h => Quotient.sound (neg_eqv h)
def inv : Rational → Rational :=
  Quotient.lift (fun x => mk (Frac.inv x)) fun _ _ h => Quotient.sound (inv_eqv h)
def le : Rational → Rational → Prop :=
  Quotient.lift₂ Frac.Le fun _ _ _ _ h h' =>
    propext ⟨le_eqv h h', le_eqv (Eq.symm h) (Eq.symm h')⟩

instance : OrderedField Rational where
  add := add
  mul := mul
  neg := neg
  div a b := mul a (inv b)
  le := le
  zero := mk (int 0)
  one := mk (int 1)
  add_assoc a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    rename_i x y z
    refine sound ?_
    show ((x.n * y.d + y.n * x.d) * z.d + z.n * (x.d * y.d)) * (x.d * (y.d * z.d)) =
      (x.n * (y.d * z.d) + (y.n * z.d + z.n * y.d) * x.d) * (x.d * y.d * z.d)
    simp only [Int.add_mul]
    ac_rfl
  add_comm a b := by
    induction a using Quotient.ind; induction b using Quotient.ind
    rename_i x y
    refine sound ?_
    show (x.n * y.d + y.n * x.d) * (y.d * x.d) = (y.n * x.d + x.n * y.d) * (x.d * y.d)
    ac_rfl
  add_zero a := by
    induction a using Quotient.ind
    rename_i x
    refine sound ?_
    show (x.n * 1 + 0 * x.d) * x.d = x.n * (x.d * 1)
    rw [Int.mul_one, Int.zero_mul, Int.add_zero, Int.mul_one]
  add_neg a := by
    induction a using Quotient.ind
    rename_i x
    refine sound ?_
    show (x.n * x.d + -x.n * x.d) * 1 = 0 * (x.d * x.d)
    rw [← Int.add_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul, Int.zero_mul]
  mul_assoc a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    rename_i x y z
    refine sound ?_
    show (x.n * y.n * z.n) * (x.d * (y.d * z.d)) = (x.n * (y.n * z.n)) * (x.d * y.d * z.d)
    ac_rfl
  mul_comm a b := by
    induction a using Quotient.ind; induction b using Quotient.ind
    rename_i x y
    refine sound ?_
    show (x.n * y.n) * (y.d * x.d) = (y.n * x.n) * (x.d * y.d)
    ac_rfl
  mul_one a := by
    induction a using Quotient.ind
    rename_i x
    refine sound ?_
    show (x.n * 1) * x.d = x.n * (x.d * 1)
    rw [Int.mul_one, Int.mul_one]
  div_mul a b hb := by
    induction a using Quotient.ind; induction b using Quotient.ind
    rename_i x y
    have h : ¬ y.n = 0 := by
      intro h
      refine hb (sound ?_)
      show y.n * 1 = 0 * y.d
      rw [h, Int.zero_mul, Int.zero_mul]
    have e : inv (Quotient.mk _ y) = mk (Frac.inv y) := rfl
    show mul (mul _ (inv (Quotient.mk _ y))) _ = _
    rw [e]
    unfold Frac.inv
    rw [dif_neg h]
    refine sound ?_
    show (x.n * (y.n * y.d) * y.n) * x.d = x.n * (x.d * (y.n * y.n) * y.d)
    ac_rfl
  mul_add a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    rename_i x y z
    refine sound ?_
    show (x.n * (y.n * z.d + z.n * y.d)) * (x.d * y.d * (x.d * z.d)) =
      (x.n * y.n * (x.d * z.d) + x.n * z.n * (x.d * y.d)) * (x.d * (y.d * z.d))
    simp only [Int.add_mul, Int.mul_add]
    ac_rfl
  zero_ne_one h := by
    have h : (0 : Int) * 1 = 1 * 1 := Quotient.exact h
    exact absurd h (by decide)
  le_trans a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    rename_i x y z
    intro (h : x.n * y.d ≤ y.n * x.d) (h' : y.n * z.d ≤ z.n * y.d)
    show x.n * z.d ≤ z.n * x.d
    refine Int.le_of_mul_le_mul_right ?_ y.pos
    calc x.n * z.d * y.d = x.n * y.d * z.d := by ac_rfl
      _ ≤ y.n * x.d * z.d := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt z.pos)
      _ = y.n * z.d * x.d := by ac_rfl
      _ ≤ z.n * y.d * x.d := Int.mul_le_mul_of_nonneg_right h' (Int.le_of_lt x.pos)
      _ = z.n * x.d * y.d := by ac_rfl
  le_antisymm a b := by
    induction a using Quotient.ind; induction b using Quotient.ind
    intro h h'
    exact sound (Int.le_antisymm h h')
  le_total a b := by
    induction a using Quotient.ind; induction b using Quotient.ind
    exact Int.le_total _ _
  add_le_add a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    rename_i x y z
    intro (h : x.n * y.d ≤ y.n * x.d)
    show (x.n * z.d + z.n * x.d) * (y.d * z.d) ≤ (y.n * z.d + z.n * y.d) * (x.d * z.d)
    rw [Int.add_mul, Int.add_mul]
    have e : z.n * x.d * (y.d * z.d) = z.n * y.d * (x.d * z.d) := by ac_rfl
    rw [e]
    refine Int.add_le_add ?_ (Int.le_refl _)
    calc x.n * z.d * (y.d * z.d) = x.n * y.d * (z.d * z.d) := by ac_rfl
      _ ≤ y.n * x.d * (z.d * z.d) :=
        Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos z.pos z.pos))
      _ = y.n * z.d * (x.d * z.d) := by ac_rfl
  mul_nonneg a b := by
    induction a using Quotient.ind; induction b using Quotient.ind
    rename_i x y
    intro (h : 0 * x.d ≤ x.n * 1) (h' : 0 * y.d ≤ y.n * 1)
    show 0 * (x.d * y.d) ≤ x.n * y.n * 1
    rw [Int.zero_mul, Int.mul_one] at *
    exact Int.mul_nonneg h h'

end Rational
end PolyDensity
