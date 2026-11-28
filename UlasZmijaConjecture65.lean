module

public import OddPartProjection
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Disproof of Conjecture 6.5 of Ulas and Żmija. The sequence is the odd part
of the coefficient of the doubled-one binary partition product, minus one, valued at 2.
Every valuation from 12 onward recurs along a single family with m fixed at 1023. -/

@[expose] public section

namespace OddPart
open BaseFour
noncomputable section

def oddPartVal (a : ℤ) : ℕ := padicValInt 2 (a / (2:ℤ)^padicValInt 2 a - 1)
def u (m n : ℕ) := oddPartVal (c m n)

private theorem valuation_of_odd_factor (k : ℕ) (d : ℤ) :
    padicValInt 2 ((2:ℤ)^k*(2*d+1))=k := by
  rw [padicValInt.of_ne_one_ne_zero]
  apply multiplicity_eq_of_dvd_of_not_dvd (dvd_mul_right _ _)
  rintro ⟨b,hb⟩
  rw [pow_succ,mul_assoc] at hb
  have := mul_left_cancel₀ (by positivity : (2:ℤ)^k ≠ 0) hb
  omega

private theorem value_of_shape {a d : ℤ} (t : ℕ)
    (ha : a=2048*(1+(2:ℤ)^(12+t)*(2*d+1))) :
    padicValInt 2 a=11 ∧ oddPartVal a=12+t := by
  let z := 1+(2:ℤ)^(12+t)*(2*d+1)
  have hv : padicValInt 2 a=11 := by
    rw [show a=(2:ℤ)^11*(2*(2048*2^t*(2*d+1))+1) by rw [ha,pow_add]; ring]
    apply valuation_of_odd_factor
  have hdiv : a / (2:ℤ)^11 = z := by
    change a / 2048=z
    rw [show a=2048*z from ha,Int.mul_ediv_cancel_left _ (by decide : (2048:ℤ) ≠ 0)]
  refine ⟨hv,?_⟩
  rw [oddPartVal,hv,hdiv,show z-1=(2:ℤ)^(12+t)*(2*d+1) by dsimp [z]; ring]
  apply valuation_of_odd_factor

/-- With any lower bound on the block index, the exact prescribed valuation occurs. -/
theorem exact_block_values (t K : ℕ) : ∃ j ≥ K,
    padicValInt 2 (c 1023 (index j))=11 ∧ u 1023 (index j)=12+t := by
  obtain ⟨w,hw,hi⟩ := seed_difference
  obtain ⟨r,hr⟩ := seed_evaluation
  have hq : Cong (2^22) (E seed) 1024 := ⟨2+4*r,by rw [hr]; norm_num; ring⟩
  obtain ⟨j,hj,d,hd⟩ := exact_levels block_projection hw hi hq t K
  refine ⟨j,hj,value_of_shape t (d:=d) ?_⟩
  rw [counts]
  change 2*E (orbit j seed)=_
  rw [hd,pow_add,pow_add]; ring

theorem index_grows (j : ℕ) : j ≤ index j := by
  have h : j ≤ blockIndex j := by
    induction j with
    | zero => simp [blockIndex]
    | succ j ih => rw [blockIndex]; omega
  unfold index; omega

/-- At m=1023 every integer at least twelve occurs arbitrarily far out. -/
theorem exact_values_recur (v N : ℕ) (hv : 12 ≤ v) :
    ∃ n ≥ N, 0<n ∧ padicValInt 2 (c 1023 n)=11 ∧ u 1023 n=v := by
  obtain ⟨j,hj,hc,hu⟩ := exact_block_values (v-12) N
  exact ⟨index j,le_trans hj (index_grows j),by unfold index; omega,hc,by omega⟩

theorem fixed_parameter_unbounded (bound : ℕ) : ∃ n > 0, bound < u 1023 n := by
  obtain ⟨n,_,hn,_,hu⟩ := exact_values_recur (12+bound) 0 (by omega)
  exact ⟨n,hn,by omega⟩

/-- Negation of boundedness on positive indices, with the parameter family of Conjecture 6.5. -/
theorem conjecture65_false :
    ¬ (∀ k : ℕ, 0 < k → ∃ bound : ℕ, ∀ n : ℕ, 0 < n → u (2^(2*k)-1) n ≤ bound) := by
  intro h
  obtain ⟨bound,hb⟩ := h 5 (by decide)
  obtain ⟨n,hn,hv⟩ := fixed_parameter_unbounded bound
  exact (Nat.not_le_of_lt hv) (hb n hn)

/-- The small explicit witness also violates the proposed numerical bound 2k=10. -/
theorem index34 : padicValInt 2 (c 1023 34)=11 ∧ u 1023 34=13 := by
  obtain ⟨r,hr⟩ := seed_evaluation
  have hc : c 1023 34 = 2*E seed := counts 0
  exact value_of_shape 1 (d:=r) (by rw [hc,hr]; norm_num; ring)

end
end OddPart

#print axioms OddPart.from_product
#print axioms OddPart.index34
#print axioms OddPart.exact_values_recur
#print axioms OddPart.conjecture65_false
