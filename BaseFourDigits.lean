module

public import BaseFourSeries
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Inductions

@[expose] public section

namespace BaseFour
open BinaryDilation
noncomputable section
abbrev P := Polynomial ℤ
local notation "t" => (Polynomial.X : P)
abbrev Q := QuadraticAlgebra P (-2*t) (2*t)
def W : Q := QuadraticAlgebra.omega
def reduce : P →+* Q := (Polynomial.aeval W).toRingHom
def val : P →+* Series := (Polynomial.aeval (2*Y : Series)).toRingHom
@[simp] theorem redX : reduce t = W := Polynomial.aeval_X _
@[simp] theorem valX : val t = 2*Y := Polynomial.aeval_X _

def part (d : Bool) (z : Q) := if d then t*z.im else z.re+t*z.im
def next (e : ℕ) (d : Bool) (p : P) := part d (reduce ((t-1)^e*p))

def decode (z : Q) := expand₂ (val z.re) + expand₂ (val z.im) * (2*Y)

theorem decode_red (p : P) : decode (reduce p) = val p := by
  have h : (2*Y)^2 = 2*expand₂ (2*Y)*(2*Y-1) := by
    rw [map_mul, map_ofNat]
    have hy := squareY
    unfold H at hy
    linear_combination 4 * hy
  induction p using Polynomial.recOnHorner with
  | M0 => simp [decode]
  | MC p a _ _ ih =>
    have hr : reduce (Polynomial.C a) = (a:Q) := by simp [reduce]
    have hv : val (Polynomial.C a) = (a:Series) := by simp [val]
    rw [map_add, map_add, hr, hv, ← ih]
    simp [decode, map_add] <;> ring
  | MX p _ ih =>
    rw [map_mul, redX, map_mul, valX, ← ih]
    simp [decode,W, map_add, map_mul, map_ofNat] at * <;> linear_combination -(expand₂ (val (reduce p).im)) * h

theorem split_val (p : P) : val p =
    expand₂ (val (part false (reduce p))) +
    expand₂ (val (part true (reduce p))) * PowerSeries.X := by
  rw [← decode_red, decode]
  simp only [part, Bool.false_eq_true, ite_false, ite_true, map_add, map_mul, valX]
  have h : 2*Y = expand₂ (2*Y)*(1+PowerSeries.X) := by
    rw [map_mul,map_ofNat]; linear_combination 2*Y_split
  rw [map_mul, map_ofNat] at h
  simp only [map_ofNat]
  linear_combination (expand₂ (val (reduce p).im))*h

def output (m : ℕ) (phase : Bool) (p : P) (n : ℕ) :=
  PowerSeries.coeff n (val p * tail m phase)

theorem digit_output (m : ℕ) (b d : Bool) (p : P) (n : ℕ) :
    output m b p (2*n+d.toNat) = output m (!b) (next (exponent m b) d p) n := by
  unfold output
  rw [tail_eq m b]
  let q := (t-1)^(exponent m b)*p
  have h : val p * (H^(exponent m b)*expand₂ (tail m (!b))) =
      val q * expand₂ (tail m (!b)) := by simp [q,H]; ring
  rw [h,split_val q,add_mul]
  rw [show expand₂ (val (part true (reduce q))) * PowerSeries.X * expand₂ (tail m (!b)) =
           (expand₂ (val (part true (reduce q))) * expand₂ (tail m (!b))) * PowerSeries.X by ring,
      ← map_mul, ← map_mul, coeff_split]
  cases d <;> rfl

end
end BaseFour
