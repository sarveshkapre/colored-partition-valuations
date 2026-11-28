module

public import BaseFourSeries

@[expose] public section

namespace BaseFour
open BinaryDilation PowerSeries
noncomputable section
abbrev E₄ := expand (R:=ℤ) 4 (by decide)
def weight (i : ℕ) : ℤ := match i with | 0 => 1 | 1 => -3 | 2 => 3 | _ => -1
def digits (n : ℕ) : ℤ := if n=0 then 1 else weight (n%4)*digits (n/4)
termination_by n
decreasing_by omega

theorem digit_formula (q r : ℕ) (hr : r<4) :
    digits (4*q+r) = weight r*digits q := by
  rw [digits]
  split_ifs with hz
  · have : q=0 := by omega
    subst q; have : r=0 := by omega
    subst r; simp [digits,weight]
  · rw [show (4*q+r)%4=r by omega,show (4*q+r)/4=q by omega]

def G : Series := mk digits
def A : Series := (1-X)*G

theorem G_expand : G = (1-X)^3*E₄ G := by
  have shift (q r i : ℕ) (hr : r<4) (hi : i<4) :
      coeff (4*q+r) (E₄ G * X^i) = if r=i then digits q else 0 := by
    rw [coeff_mul_X_pow',coeff_expand]
    simp only [G,coeff_mk]
    split_ifs <;> first | rfl | congr 1 <;> omega
  ext n
  let q := n/4
  let r := n%4
  have hn : n = 4*q+r := by dsimp [q,r];omega
  have hr : r<4 := Nat.mod_lt _ (by decide)
  rw [hn]
  have hp : (1-X)^3*E₄ G = E₄ G*X^0 - 3*(E₄ G*X^1)+3*(E₄ G*X^2)-E₄ G*X^3 := by ring
  have hthree (f : Series) : coeff (4*q+r) (3*f) = 3*coeff (4*q+r) f := by
    simpa using coeff_C_mul (4*q+r) f (3:ℤ)
  rw [hp,map_sub,map_add,map_sub,hthree,hthree,shift _ _ 0 hr (by decide),
    shift _ _ 1 hr (by decide),shift _ _ 2 hr (by decide),shift _ _ 3 hr (by decide)]
  rw [G,coeff_mk]
  rw [digit_formula q r hr]
  interval_cases r <;> simp [weight] <;> ring

theorem inverse : A*D 1 = 1 := by
  let f := B₄^3 * G
  have hf : f = E₄ f := by
    unfold f
    conv_lhs => rw [B₄_eq,←four_expand,G_expand]
    simp only [map_mul,map_pow]
    calc (Y * E₄ B₄)^3 * ((1-X)^3*E₄ G) =
         (Y*(1-X))^3 * ((E₄ B₄)^3*E₄ G) := by ring
         _ = _ := by rw [Y_inv]; ring
  have hz : constantCoeff f = 1 := by
    simp only [f,map_mul,map_pow,←coeff_zero_eq_constantCoeff,B₄,G,coeff_mk]
    norm_num [four,digits]
  have hz' : ∀ n > 0, coeff n f = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      conv_lhs => rw [hf,coeff_expand]
      split_ifs with h
      · exact ih _ (by omega) (by omega)
      · rfl
  have h1 : f=1 := by
    ext n
    rcases eq_or_ne n 0 with rfl|hn
    · simpa [coeff_zero_eq_constantCoeff] using hz
    · simp [hz' _ (by omega : 0<n),coeff_one,hn]
  calc A*D 1 = (Y*(1-X))*f := by simp [A,D,f]; ring
       _ = 1 := by rw [Y_inv,h1,mul_one]

theorem zeros_inverse (j q : ℕ) :
    coeff (16^j*(16*q+8)) A = 0 := by
  have subc (n : ℕ) : coeff (n+1) A = digits (n+1)-digits n := by
    simp [A,sub_mul,mul_comm X G,coeff_succ_mul_X,G,coeff_mk]
  have dd (q r : ℕ) (h : r<4) := digit_formula q r h
  have hz (k : ℕ) : digits (16*k) = digits k := by
    rw [show 16*k=4*(4*k+0)+0 by omega,dd _ 0 (by decide),dd _ 0 (by decide)]
    simp [weight]
  have hm (k : ℕ) : digits (16*k+15) = digits k := by
    rw [show 16*k+15=4*(4*k+3)+3 by omega,dd _ 3 (by decide),dd _ 3 (by decide)]
    simp [weight]
  induction j with
  | zero =>
    simp only [pow_zero,one_mul]
    rw [show 16*q+8=(16*q+7)+1 by omega,subc,show 16*q+7+1=4*(4*q+2)+0 by omega,
      show 16*q+7=4*(4*q+1)+3 by omega,dd _ 0 (by decide),dd _ 3 (by decide),
      dd _ 2 (by decide),dd _ 1 (by decide)]
    simp [weight]
  | succ j ih =>
    let k := 16^j*(16*q+8)
    have hk : 0<k := by dsimp [k];positivity
    have hh : coeff k A = 0 := ih
    obtain ⟨w,hw⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    change coeff (16^(j+1)*(16*q+8)) A = 0
    rw [pow_succ',mul_assoc,←show k=16^j*(16*q+8) from rfl,hw]
    rw [hw] at hh
    rw [show 16*(w+1)=(16*w+15)+1 by omega,subc,show 16*w+15+1=16*(w+1) by omega,hz,hm]
    rwa [subc] at hh

end
end BaseFour
