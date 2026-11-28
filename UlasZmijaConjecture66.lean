module

public import BaseFourAutomatic
public import BaseFourProduct

/-! Ulas and Żmija, Ramanujan Journal 55 (2021), 623–660, Conjecture 6.6.
The positive-parameter counts agree with the colored Euler product at every
index by `S_from_Euler_product`. Valuation formulas involving ν₂(2n) use
positive n. At index zero the count is one. -/

@[expose] public section

namespace BaseFour
open BinaryDilation PowerSeries
noncomputable section

theorem four_dvd_iff {m : ℕ} (hm : 0<m) (n k : ℕ) :
    (4:ℤ)^k ∣ S m n ↔ k ≤ phi m n := by
  have hf : FiniteMultiplicity (2:ℤ) (S m n) :=
    Int.finiteMultiplicity_iff.mpr ⟨by decide,(S_pos hm n).ne'⟩
  have hpow : (4:ℤ)^k = 2^(2*k) := by rw [pow_mul]; norm_num
  rw [hpow,hf.pow_dvd_iff_le_multiplicity,phi,v₂,padicValInt.of_ne_one_ne_zero]
  norm_num only [Nat.cast_ofNat] at *
  omega

theorem partOne {m : ℕ} (hm : m%8=6) (B : ℕ) :
    ∃ n>0, B < phi m n := by
  obtain ⟨n,hn,hd⟩ := unbounded m hm (B+1)
  exact ⟨n,hn,(four_dvd_iff (by omega) _ _).mp hd⟩

def a (n : ℕ) := phi 1 (n+1)
def b (n : ℕ) := phi 2 (n+1)

theorem aAt (n h q : ℕ) (hh : n+1=2^h*(2*q+1)) : a n=oddSmall h/2 := by
  rw [a,phi,hh,odd_one (m:=1) (by decide)]
theorem bAt (n h q : ℕ) (hh : n+1=2^h*(2*q+1)) : b n=evenSmall h/2 := by
  rw [b,phi,hh,two_mod_eight (m:=2) (by decide)]

def PartThree :=
  a 0=1 ∧ a 7=1 ∧ a 1=0 ∧ a 3=0 ∧ ∀ n,
    a (4*n+2)=a (4*n) ∧ a (8*n+5)=a (4*n+1) ∧
    a (8*n+3)=a (4*n+1) ∧ a (8*n+1)=a (4*n+1) ∧
    a (16*n+7)=a (2*n) ∧ a (16*n+15)=a n

theorem partThree : PartThree := by
  refine ⟨aAt 0 0 0 rfl,aAt 7 3 0 rfl,aAt 1 1 0 rfl,aAt 3 2 0 rfl,?_⟩
  intro n
  obtain ⟨h,q,he⟩ := split_index (n+1) (by omega)
  have h16 : 16*n+15+1=2^(h+4)*(2*q+1) := by rw [pow_add];linear_combination 16*he
  rw [aAt _ 0 (2*n+1) (by omega),aAt _ 0 (2*n) (by omega),
      aAt _ 1 (2*n+1) (by omega),aAt _ 1 n (by omega),aAt _ 2 n (by omega),
      aAt _ 1 (2*n) (by omega),aAt _ 3 n (by omega),aAt _ 0 n (by omega),
      aAt _ _ _ h16,aAt _ _ _ he]
  simp [oddSmall]

def PartFour :=
  b 0=1 ∧ b 1=1 ∧ b 3=2 ∧ ∀ n,
    b (4*n+2)=b (4*n) ∧ b (4*n+1)=b (4*n) ∧ b (8*n+7)=b (2*n+1) ∧
    b (16*n+11)=b (8*n+3) ∧ b (16*n+3)=b (8*n+3)

theorem partFour : PartFour := by
  refine ⟨bAt 0 0 0 rfl,bAt 1 1 0 rfl,bAt 3 2 0 rfl,?_⟩
  intro n
  obtain ⟨h,q,he⟩ := split_index (n+1) (by omega)
  have h8 : 8*n+7+1=2^(h+3)*(2*q+1) := by rw [pow_add];linear_combination 8*he
  have h2 : 2*n+1+1=2^(h+1)*(2*q+1) := by rw [pow_add];linear_combination 2*he
  rw [bAt _ 0 (2*n+1) (by omega),bAt _ 0 (2*n) (by omega),bAt _ 1 n (by omega),
    bAt _ _ _ h8,bAt _ _ _ h2,bAt _ 2 (2*n+1) (by omega),bAt _ 2 n (by omega),
    bAt _ 2 (2*n) (by omega)]
  simp [evenSmall,show (h+3)%2=(h+1)%2 by omega]

theorem partFive (s n : ℕ) (hs : 2≤s) (hn : n>0) :
    v₂ (S (2^s) n) = s+1+v₂ ((2*n:ℕ):ℤ)%2 ∧
    phi (2^s) n = (s+1)/2 + ((s+1)*v₂ ((2*n:ℕ):ℤ))%2 := by
  obtain ⟨h,q,rfl⟩ := split_index n hn.ne'
  have hm : 2^s=4*2^(s-2)*(2*0+1) := by
    conv_lhs => rw [show s=(s-2)+2 by omega]
    simp [pow_add];ring
  have hv := odd_val (powers_formula (s-2) 0 h q)
  rw [←hm] at hv
  have hi : 2*(2^h*(2*q+1))=2^(h+1)*(2*q+1) := by ring
  rw [hi,idx_val,phi,hv]
  rw [Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one (s+1) with he|he <;> rw [he] <;> simp <;> omega

theorem partSix (s m n : ℕ) (hs : 3≤s) :
    phi (2^s*m+2^(s-1)) n = phi (2^(s-1)) n := by
  rcases eq_or_ne n 0 with rfl|hn
  · have hz (u : ℕ) : S u 0=1 := by
      rw [S,coeff_zero_eq_constantCoeff];exact coeff_tail_zero u false
    simp [phi,hz]
  obtain ⟨h,q,rfl⟩ := split_index n hn
  have he : 4*2^(s-3)=2^(s-1) := by
    rw [show s-1=s-3+2 by omega,pow_add];ring
  have ht : 2^s=2^(s-1)*2 := by
    conv_lhs => rw [show s=s-1+1 by omega,pow_succ]
  have hm : 2^s*m+2^(s-1)=4*2^(s-3)*(2*m+1) := by rw [he,ht];ring
  unfold phi;rw [hm,odd_val (powers_formula (s-3) m h q)]
  have h1 := odd_val (powers_formula (s-3) 0 h q)
  simp [he] at h1;rw [h1]

/-- The six assertions in their published order, for positive color counts. -/
theorem conjecture_6_6 :
    (∀ m : ℕ, m%8=6 → ∀ B, ∃ n>0, B<phi m n) ∧
    (∀ m : ℕ, 0<m → m%8≠6 → FourAutomatic (phi m)) ∧
    PartThree ∧ PartFour ∧
    (∀ s n : ℕ, 2≤s → 0<n →
      v₂ (S (2^s) n) = s+1+v₂ ((2*n:ℕ):ℤ)%2 ∧
      phi (2^s) n = (s+1)/2 + ((s+1)*v₂ ((2*n:ℕ):ℤ))%2) ∧
    (∀ s m n : ℕ, 3≤s → phi (2^s*m+2^(s-1)) n = phi (2^(s-1)) n) :=
  ⟨fun _ => partOne, fun _ => automatic, partThree,partFour,partFive,partSix⟩

#print axioms S_from_Euler_product
#print axioms conjecture_6_6
end
end BaseFour
