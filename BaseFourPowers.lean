module

public import BaseFourBoundedChecks
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace BaseFour
open BinaryDilation PowerSeries
noncomputable section
def v₂ (z : ℤ) := padicValInt 2 z
def phi (m n : ℕ) := v₂ (S m n) / 2

theorem split_index (n : ℕ) (hn : n ≠ 0) : ∃ h q : ℕ, n = 2^h*(2*q+1) := by
  obtain ⟨h,u,⟨q,hq⟩,hu⟩ := Nat.exists_eq_two_pow_mul_odd hn
  exact ⟨h,q,by rw [hu,hq]⟩

def OddTimes (k : ℕ) (a : ℤ) := ∃ c : ℤ, a=2^k*(2*c+1)

theorem exact_odd {k : ℕ} {a : ℤ} (h : Exact k a) : OddTimes k a := by
  refine ⟨a/2^(k+1),?_⟩
  have hf := Int.emod_add_mul_ediv a (2^(k+1))
  rw [show a%2^(k+1)=2^k from h] at hf
  linear_combination -hf

theorem odd_val {k : ℕ} {a : ℤ} (h : OddTimes k a) : v₂ a=k := by
  obtain ⟨c,rfl⟩ := h
  rw [v₂,padicValInt.of_ne_one_ne_zero]
  apply multiplicity_eq_of_dvd_of_not_dvd (dvd_mul_right _ _)
  rintro ⟨b,hb⟩
  rw [pow_succ,mul_assoc] at hb
  have := mul_left_cancel₀ (by positivity : (2:ℤ)^k ≠ 0) hb
  omega

theorem idx_val (h q : ℕ) : v₂ ((2^h*(2*q+1):ℕ):ℤ) = h := by
  apply odd_val
  exact ⟨q,by push_cast; ring⟩

theorem trg4 (h : ℕ) : target 4 (trailingTag h) = 4 - h%2 := by
  unfold target trailingTag; split_ifs <;> omega

theorem D4_coeff (h q : ℕ) : Exact (4-h%2) (S 4 (2^h*(2*q+1))) := by
  rw [← trg4]; exact fixed_formula cert4 _ _

def unit4 : Series := mk (fun n => coeff n (D 4-1) / 8)
theorem unit4_eq : D 4 = 1+8*unit4 := by
  have hd (n : ℕ) : (8:ℤ) ∣ coeff n (D 4-1) := by
    rcases eq_or_ne n 0 with rfl|hn
    · have hh := coeff_tail_zero 4 false
      change constantCoeff (D 4)=1 at hh
      simp [coeff_zero_eq_constantCoeff,hh]
    · obtain ⟨h,q,rfl⟩ := split_index n hn
      have hh := D4_coeff h q
      have h₀ : 2^h*(2*q+1) ≠ 0 := by positivity
      rw [map_sub,coeff_one,if_neg h₀,sub_zero]
      change (8:ℤ) ∣ S 4 _
      rcases Nat.mod_two_eq_zero_or_one h with hp|hp <;> rw [hp] at hh <;>
        norm_num [Exact] at hh <;> omega
  have h8 (n : ℕ) : coeff n ((8:Series)*unit4) = 8*coeff n unit4 := by
    simpa using (coeff_C_mul n unit4 (8:ℤ))
  ext n
  have hh := Int.mul_ediv_cancel' (hd n)
  rw [map_add,h8,unit4,coeff_mk]
  rw [hh,map_sub]; ring

theorem unit4_class (h q : ℕ) :
    if h%2=0 then (coeff (2^h*(2*q+1)) unit4)%4=2
    else (coeff (2^h*(2*q+1)) unit4)%2=1 := by
  have hh := D4_coeff h q
  have hn : 2^h*(2*q+1) ≠ 0 := by positivity
  simp only [unit4,coeff_mk,map_sub,coeff_one,if_neg hn,sub_zero]
  change (if _ then (S 4 _ / 8)%4=2 else (S 4 _ /8)%2=1)
  rcases Nat.mod_two_eq_zero_or_one h with hp|hp <;> rw [hp] at hh ⊢ <;>
    norm_num [Exact] at hh ⊢ <;> omega

theorem pow_colors (m u : ℕ) : D (m*u) = D m ^u := by simp [D,pow_mul]

theorem liftPower (s u : ℕ) :
    ∃ R : Series, D (4*2^s*u) = 1 + (2:Series)^(s+3)*((u:Series)*unit4+4*R) := by
  have evenPow (j : ℕ) : ∃ r : Series,
      D (4*2^j) = 1+2^(j+3)*(unit4+4*r) := by
    induction j with
    | zero => exact ⟨0,by norm_num; exact unit4_eq⟩
    | succ j ih =>
      obtain ⟨r,hr⟩ := ih
      refine ⟨r+2^j*(unit4+4*r)^2,?_⟩
      rw [pow_succ,←mul_assoc,pow_colors,hr]
      ring
  obtain ⟨r,hr⟩ := evenPow s
  rw [pow_colors,hr]
  induction u with
  | zero => exact ⟨0, by simp⟩
  | succ u ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w+r+2^(s+1)*((u:Series)*unit4+4*w)*(unit4+4*r),?_⟩
    rw [pow_succ,hw]; push_cast; ring

theorem coeff_scaled (s : ℕ) (a : ℤ) (f : Series) (n : ℕ) :
    coeff n ((a:Series)^s*f) = a^s*coeff n f := by
  simpa using (coeff_C_mul n f (a^s))

theorem powers_formula (s u h q : ℕ) :
    OddTimes (s+4-h%2) (S (4*2^s*(2*u+1)) (2^h*(2*q+1))) := by
  obtain ⟨r,hr⟩ := liftPower s (2*u+1)
  let n := 2^h*(2*q+1)
  have hn : n ≠ 0 := by dsimp [n];positivity
  have hc : S (4*2^s*(2*u+1)) n = 2^(s+3)*(((2*u+1:ℕ):ℤ)*coeff n unit4+4*coeff n r) := by
    have hh (f : Series) : coeff n (2^(s+3)*f) = (2:ℤ)^(s+3)*coeff n f := by simpa using coeff_scaled (s+3) 2 f n
    unfold S; rw [hr,map_add,coeff_one,if_neg hn,zero_add,hh,map_add]
    have ha := coeff_C_mul n unit4 ((2*u+1:ℕ):ℤ)
    have hb := coeff_C_mul n r (4:ℤ)
    push_cast at ha hb ⊢
    simp at ha hb
    rw [ha]; simp
  have hu := unit4_class h q
  change (if _ then coeff n unit4 %4 = 2 else coeff n unit4 %2 = 1) at hu
  rcases Nat.mod_two_eq_zero_or_one h with hp|hp
  · rw [if_pos hp] at hu
    rw [hp,Nat.sub_zero,hc]
    refine ⟨(2*(u:ℤ)+1)*(coeff n unit4/4)+u+coeff n r,?_⟩
    have hh : coeff n unit4 = 4*(coeff n unit4/4)+2 := by omega
    conv_lhs => rw [hh]
    push_cast; ring
  · rw [if_neg (by omega)] at hu
    rw [hp,show s+4-1=s+3 by omega,hc]
    refine ⟨(2*(u:ℤ)+1)*(coeff n unit4/2)+u+2*coeff n r,?_⟩
    have hh : coeff n unit4 = 2*(coeff n unit4/2)+1 := by omega
    conv_lhs => rw [hh]
    push_cast; ring

end
end BaseFour
