module

public import BaseFourPowers
public import BaseFourInverse

@[expose] public section

namespace BaseFour
open BinaryDilation PowerSeries
noncomputable section

theorem series_cong {M : ℕ} {f g : Series} (hh : Cong M f g) (n : ℕ) :
    Cong M (coeff n f) (coeff n g) := by
  obtain ⟨r,rfl⟩ := hh
  refine ⟨coeff n r,?_⟩
  have h : coeff n ((M:Series)*r) = (M:ℤ)*coeff n r := by simpa using coeff_C_mul n r (M:ℤ)
  rw [map_add,h]

theorem color_period {k M : ℕ} (hh : Cong M (D k) 1) (q r : ℕ) :
    Cong M (D (k*q+r)) (D r) := by
  obtain ⟨u,hu⟩ := hh
  induction q with
  | zero => exact ⟨0,by simp⟩
  | succ q ih =>
    obtain ⟨v,hv⟩ := ih
    have h : D (k*(q+1)+r) = D (k*q+r)*D k := by
      rw [show k*(q+1)+r=(k*q+r)+k by ring];simp [D,pow_add]
    exact ⟨v+D r*u+M*v*u,by rw [h,hv,hu];ring⟩

theorem class_transfer {m k M r h q : ℕ} (hm : m%k=r)
    (hp : Cong M (D k) 1) (hr : cert r=true) (hd : (2:ℤ)^(target r (trailingTag h)+1) ∣ M) :
    Exact (target r (trailingTag h)) (S m (2^h*(2*q+1))) := by
  have eqn : k*(m/k)+r=m := by rw [←hm];exact Nat.div_add_mod m k
  exact exact_cong (series_cong (eqn ▸ color_period hp (m/k) r) _) hd (fixed_formula hr h q)

theorem invParity : Cong 2 A 1 := by
  have odds (n : ℕ) : digits n % 2=1 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [digits]
      split_ifs with h
      · decide
      · rw [Int.mul_emod,ih _ (by omega)]
        have hw : n%4 < 4 := Nat.mod_lt _ (by decide)
        generalize n%4=v at hw ⊢
        interval_cases v <;> decide
  let r := A-1
  have he (n : ℕ) : (2:ℤ) ∣ coeff n r := by
    cases n with
    | zero =>
      have hg : constantCoeff G=1 := by rw [←coeff_zero_eq_constantCoeff,G,coeff_mk,digits];decide
      simp [r,A,coeff_zero_eq_constantCoeff,hg]
    | succ n =>
      have hn : n+1 ≠ 0 := by omega
      simp [r,A,sub_mul,coeff_one,hn,G]
      have h₀ := odds n
      have h₁ := odds (n+1)
      omega
  let f : Series := mk fun n => coeff n r / 2
  refine ⟨f,?_⟩
  ext n
  have hf := Int.mul_ediv_cancel' (he n)
  have hd : coeff n (2*f)=2*(coeff n r/2) := by simp [two_mul,map_add,f]
  change coeff n A = coeff n (1+2*f)
  rw [map_add,hd,hf];simp [r]

theorem inverse_zero_class (h q : ℕ) (hh : h%4=3) :
    coeff (2^h*(2*q+1)) A=0 := by
  have he : h=4*(h/4)+3 := by omega
  convert zeros_inverse (h/4) q using 2
  conv_lhs => rw [he,pow_add,pow_mul]
  ring

theorem odd_high {m s u h q : ℕ} (hm : m+1=4*2^s*(2*u+1)) (hh : h%4=3) :
    OddTimes (s+3) (S m (2^h*(2*q+1))) := by
  let n := 2^h*(2*q+1)
  obtain ⟨r,hr⟩ := liftPower s (2*u+1)
  obtain ⟨f,hf⟩ := invParity
  let a : Series := (2*u+1:ℕ)
  let g := a*unit4
  have hD : D m = A*D (m+1) := by
    have hs : D (m+1)=D 1*D m := by simp [D,pow_succ']
    rw [hs,←mul_assoc,inverse,one_mul]
  let rem := 2*r+f*g+4*f*r
  have hd : D m = A+2^(s+3)*(g+2*rem) := by
    rw [hD,hm,hr,hf]; dsimp [g,a,rem];ring
  have hz := inverse_zero_class h q hh
  have hu := unit4_class h q
  rw [if_neg (by omega)] at hu
  change coeff n unit4 % 2 = 1 at hu
  have hao : coeff n g = (2*(u:ℤ)+1)*coeff n unit4 := by
    dsimp [g,a];simpa using coeff_C_mul n unit4 ((2*u+1:ℕ):ℤ)
  have ho : coeff n (g+2*rem) %2=1 := by
    rw [map_add,two_mul,map_add,hao]
    rw [Int.add_emod,Int.mul_emod,hu];simp;omega
  obtain ⟨w,hw⟩ : ∃ w : ℤ, coeff n (g+2*rem)=2*w+1 := ⟨coeff n (g+2*rem)/2,by omega⟩
  refine ⟨w,?_⟩
  change coeff n (D m) = _
  rw [hd,map_add,hz,zero_add,←hw]
  simpa using coeff_scaled (s+3) 2 (g+2*rem) n

def oddSmall (h : ℕ) := if h%4=0 then 2 else if h%4=3 then 2 else 1
def evenSmall (h : ℕ) := if h=0 then 3 else if h%2=1 then 2 else 4
theorem tag_mod (h : ℕ) : trailingTag h % 4 = h % 4 ∧ trailingTag h % 2 = h % 2 ∧
    (trailingTag h=0 ↔ h=0) := by
  rcases h with _|h
  · decide
  · simp [trailingTag];omega

theorem odd_one {m : ℕ} (hm : m%4=1) (h q : ℕ) :
    v₂ (S m (2^h*(2*q+1))) = oddSmall h := by
  have eqt : target 1 (trailingTag h)=oddSmall h := by simp [target,oddSmall,(tag_mod h).1]
  rw [←eqt];apply odd_val;apply exact_odd
  apply class_transfer hm (show Cong 8 (D 4) 1 from ⟨unit4,unit4_eq⟩) cert1
  simp [target];split_ifs <;> decide

theorem odd_three_low {m : ℕ} (hm : m%4=3) {h q : ℕ} (hh : h%4≠3) :
    v₂ (S m (2^h*(2*q+1))) = oddSmall h := by
  have eqt : target 3 (trailingTag h)=oddSmall h := by simp [target,oddSmall,(tag_mod h).1,hh]
  rw [←eqt];apply odd_val;apply exact_odd
  apply class_transfer hm (show Cong 8 (D 4) 1 from ⟨unit4,unit4_eq⟩) cert3
  simp [target,(tag_mod h).1,hh];split_ifs <;> decide

theorem two_mod_eight {m : ℕ} (hm : m%8=2) (h q : ℕ) :
    v₂ (S m (2^h*(2*q+1))) = evenSmall h := by
  have hp : Cong 32 (D 16) 1 := by
    obtain ⟨r,hr⟩ := liftPower 2 1
    exact ⟨_,by norm_num at hr;exact hr⟩
  rcases show m%16=2 ∨ m%16=10 by omega with h₂|h₁₀
  all_goals
    first | have H := @class_transfer m 16 32 2 h q h₂ hp cert2 |
            have H := @class_transfer m 16 32 10 h q h₁₀ hp cert10
    apply odd_val
    apply exact_odd
    simp [target,evenSmall,(tag_mod h).2.2,(tag_mod h).2.1] at H ⊢
    apply H; split_ifs <;> decide

end
end BaseFour
