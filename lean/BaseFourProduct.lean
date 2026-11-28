import BaseFourSeries
namespace BaseFour
open BinaryDilation PowerSeries
noncomputable section
local notation "dilate" => (expand (R:=ℤ) 4 (by decide))

/-- A finite Euler product. Stage h uses part sizes 1, 4, ..., 4^(h-1),
each with c colors. Each application of expand multiplies every size by four. -/
def finiteProduct (c : ℕ) : ℕ → Series
  | 0 => 1
  | h+1 => dilate (finiteProduct c h)*Y^c

theorem coeff_finite (c h n : ℕ) (hn : n<4^h) :
    coeff n (B₄^c) = coeff n (finiteProduct c h) := by
  induction h generalizing n with
  | zero =>
    have h0 : n=0 := by simpa using hn
    have hb : constantCoeff B₄=1 := by rw [←coeff_zero_eq_constantCoeff,B₄,coeff_mk,four]
    simp [h0,coeff_zero_eq_constantCoeff,hb,finiteProduct]
  | succ h ih =>
    have he : B₄^c=dilate (B₄^c)*Y^c := by
      conv_lhs => rw [B₄_eq,←four_expand,mul_pow]
      rw [map_pow,mul_comm]
    rw [he, finiteProduct,coeff_mul,coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    have hh := Finset.mem_antidiagonal.mp hij
    rw [coeff_expand,coeff_expand]
    split_ifs
    · rw [ih _ (by rw [pow_succ] at hn;omega)]
    · rfl

/-- The extra Y^m gives size one 4m colors. Every larger size has 3m colors. -/
theorem S_from_Euler_product (m n h : ℕ) (hn : n<4^h) :
    S m n = coeff n (Y^m * finiteProduct (3*m) h) := by
  rw [S,D,mul_pow,←pow_mul,coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hh := Finset.mem_antidiagonal.mp hij
  rw [coeff_finite _ h _ (by omega)]

/-- Expanded Euler product with the part size written explicitly. -/
theorem finiteProduct_eq_prod (c h : ℕ) : finiteProduct c h =
    ∏ j ∈ Finset.range h, expand (R:=ℤ) (4^j) (by positivity) (Y^c) := by
  induction h with
  | zero => simp [finiteProduct]
  | succ h ih =>
    rw [finiteProduct,ih,Finset.prod_range_succ',map_prod]
    simp only [pow_zero,expand_one_apply]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simpa only [pow_succ'] using (expand_mul (R:=ℤ) 4 (by decide) (4^i) (by positivity) (Y^c)).symm

theorem S_pos {m : ℕ} (hm : 0<m) (n : ℕ) : 0<S m n := by
  let pos (f : Series) := ∀ k, 0 < coeff k f
  have mulpos {f g : Series} (a : pos f) (b : pos g) : pos (f*g) := by
    intro k
    rw [coeff_mul];apply Finset.sum_pos
    · intro i _; exact mul_pos (a _) (b _)
    · exact ⟨(k,0),Finset.mem_antidiagonal.mpr (by simp)⟩
  have bp : pos B₄ := by
    intro k;rw [B₄,coeff_mk]
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => norm_num [four]
      | succ k =>
        rw [four]
        split_ifs <;> have hk := ih k (by omega)
        · exact add_pos hk (ih _ (by omega))
        · omega
  have yp : pos Y := by intro k;rw [coeff_Y];decide
  have dp : pos (Y*B₄^3) := by convert mulpos yp (mulpos bp (mulpos bp bp)) using 2 <;> ring
  have powpos (j : ℕ) : pos ((Y*B₄^3)^(j+1)) := by
    induction j with
    | zero => simpa using dp
    | succ j ih => rw [pow_succ];exact mulpos ih dp
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  exact powpos j n

end
end BaseFour
