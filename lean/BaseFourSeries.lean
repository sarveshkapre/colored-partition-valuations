import PartitionSeries

namespace BaseFour
open PowerSeries BinaryDilation
noncomputable section

/-- Ordinary partitions into powers of four, by deleting one unit or dividing all parts by four. -/
def four : ℕ → ℤ
  | 0 => 1
  | n+1 => four n + if 4 ∣ n+1 then four ((n+1)/4) else 0
termination_by n => n

def B₄ : Series := mk four
def D (m : ℕ) : Series := (Y * B₄^3)^m
def S (m n : ℕ) : ℤ := coeff n (D m)
def H : Series := 2*Y-1
def tail (m : ℕ) (odd : Bool) := if odd then H^m * expand₂ (D m) else D m
def exponent (m : ℕ) (odd : Bool) := if odd then m else 2*m

theorem four_expand (f : Series) :
    expand (R := ℤ) 4 (by decide) f = expand₂ (expand₂ f) := by
  exact PowerSeries.expand_mul 2 (by decide) 2 (by decide) f

theorem B₄_eq : B₄ = Y * expand₂ (expand₂ B₄) := by
  have h : B₄ * (1-X) = expand (R := ℤ) 4 (by decide) B₄ := by
    ext n
    cases n with
    | zero => simp [B₄, four, mul_sub]
    | succ n =>
      rw [mul_sub, mul_one, map_sub, coeff_succ_mul_X, coeff_expand]
      simp only [B₄, coeff_mk]
      rw [four]
      split_ifs <;> simp_all
  rw [← four_expand, ← h]
  linear_combination -B₄ * Y_inv

theorem squareY : Y^2 = H * expand₂ Y := by
  have h : H = Y*(1+X) := by unfold H; linear_combination Y_inv
  rw [h]
  calc Y^2 = Y * Y := pow_two _
       _ = _ := by nth_rw 2 [Y_split]; ring

theorem tail_eq (m : ℕ) (b : Bool) :
    tail m b = H^(exponent m b) * expand₂ (tail m (!b)) := by
  cases b with
  | true => simp [tail, exponent]
  | false =>
    simp only [tail, exponent, Bool.false_eq_true, if_false, Bool.not_false, if_true,
      map_mul, map_pow, D]
    have hy : Y^4 = H^2 * expand₂ H * expand₂ (expand₂ Y) := by
      have h := congrArg (fun z : Series => expand₂ z) squareY
      change expand₂ (Y^2) = expand₂ (H * expand₂ Y) at h
      rw [map_pow,map_mul] at h
      calc Y^4 = (Y^2)^2 := by ring
           _ = (H * expand₂ Y)^2 := congrArg (· ^ 2) squareY
           _ = _ := by rw [mul_pow,h]; ring
    have h : Y * B₄^3 = H^2 * expand₂ H * expand₂ (expand₂ (Y * B₄^3)) := by
      conv_lhs => rw [B₄_eq]
      simp only [map_mul, map_pow]
      linear_combination (expand₂ (expand₂ B₄))^3 * hy
    convert congrArg (· ^ m) h using 1 <;> simp [map_mul,map_pow,mul_pow,pow_mul] <;> ring

theorem coeff_tail_zero (m : ℕ) (b : Bool) : constantCoeff (tail m b) = 1 := by
  have hy : constantCoeff Y = 1 := by rw [← coeff_zero_eq_constantCoeff, coeff_Y]
  have hb : constantCoeff B₄ = 1 := by rw [← coeff_zero_eq_constantCoeff]; exact (coeff_mk (R := ℤ) 0 four).trans (by rw [four])
  have h2 : constantCoeff (2 : Series) = (2:ℤ) := map_ofNat _ _
  cases b <;> norm_num [tail,H,D,hy,hb,h2]

/-- In a digit transition, low even/odd pieces specify all coefficients. -/
theorem coeff_split (A B : Series) (n : ℕ) (d : Bool) :
    coeff (2*n+d.toNat) (expand₂ A + expand₂ B * X) =
      coeff n (if d then B else A) := by
  cases d <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero, if_true, if_false,
    Bool.false_eq_true, map_add, coeff_expand_mul]
  · cases n with
    | zero => simp
    | succ n =>
      rw [show 2*(n+1) = (2*n+1)+1 by omega, coeff_succ_mul_X,
        coeff_expand_of_not_dvd _ _ _ (by omega), add_zero]
  · rw [coeff_succ_mul_X, coeff_expand_mul, coeff_expand_of_not_dvd _ _ _ (by omega), zero_add]

end
end BaseFour
