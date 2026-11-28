module

public import BaseFourClasses

@[expose] public section

namespace BaseFour
open BinaryDilation PowerSeries
noncomputable section

theorem profile {m : ℕ} (hm : 0<m) (hx : m%8 ≠ 6) :
    ∃ f : ℕ → ℕ, ∀ h q, v₂ (S m (2^h*(2*q+1))) = f (trailingTag h) := by
  by_cases h0 : m%4=0
  · obtain ⟨s,u,hu⟩ := split_index (m/4) (by omega)
    have he : m=4*2^s*(2*u+1) := by rw [mul_assoc,←hu];omega
    refine ⟨fun t => s+4-t%2,?_⟩
    intro h q;dsimp only;rw [he,(tag_mod h).2.1]
    exact odd_val (powers_formula s u h q)
  by_cases h1 : m%4=1
  · refine ⟨fun t => oddSmall t,?_⟩
    intro h q; simp [odd_one h1,oddSmall,(tag_mod h).1]
  by_cases h2 : m%8=2
  · refine ⟨evenSmall,?_⟩
    intro h q; simp [two_mod_eight h2,evenSmall,(tag_mod h).2.1,(tag_mod h).2.2]
  have h3 : m%4=3 := by omega
  obtain ⟨s,u,hu⟩ := split_index ((m+1)/4) (by omega)
  have he : m+1=4*2^s*(2*u+1) := by rw [mul_assoc,←hu];omega
  refine ⟨fun t => if t%4=3 then s+3 else oddSmall t,?_⟩
  intro h q;dsimp only;rw [(tag_mod h).1]
  split_ifs with hh
  · exact odd_val (odd_high he hh)
  · simp [odd_three_low h3 hh,oddSmall,(tag_mod h).1]

/-- Least significant digit first, so foldr reads digits from most significant to least. -/
def numeral : List (Fin 4) → ℕ := List.foldr (fun d n => 4*n+d.val) 0

def FourAutomatic (f : ℕ → ℕ) : Prop :=
  ∃ (size : ℕ) (initial : Fin size) (step : Fin 4 → Fin size → Fin size)
    (out : Fin size → ℕ), ∀ w, out (w.foldr step initial) = f (numeral w)

theorem every_numeral (n : ℕ) : ∃ w, numeral w = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n=0
    · exact ⟨[],hz.symm⟩
    · obtain ⟨w,hw⟩ := ih (n/4) (by omega)
      exact ⟨⟨n%4,by omega⟩::w,by change 4*numeral w+n%4=n;rw [hw];omega⟩

def addZero (s : Fin 6) : Fin 6 := if s=5 then 5 else ⟨(s.val%4+1)%4+1,by omega⟩
def digitState (d : Fin 4) (s : Fin 6) : Fin 6 :=
  if d=0 then addZero s else if d=2 then 1 else 0

theorem state_correct (w : List (Fin 4)) :
    let s := w.foldr digitState (5 : Fin 6)
    (numeral w=0 ∧ s=5) ∨ ∃ h q, numeral w = 2^h*(2*q+1) ∧ s.val=trailingTag h := by
  induction w with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | cons d w ih =>
    change (_ ∧ _) ∨ _
    have he : numeral (d::w) = 4*numeral w+d.val := rfl
    have hs : (d::w).foldr digitState (5:Fin 6) = digitState d (w.foldr digitState 5) := rfl
    simp only [he,hs]
    fin_cases d
    · rcases ih with ⟨a,b⟩|⟨h,q,a,b⟩
      · left;rw [a,b];decide
      · right;refine ⟨h+2,q,by rw [a];simp;ring,?_⟩
        have h₀ : trailingTag h<5 := by unfold trailingTag; split <;> omega
        have h₁ : w.foldr digitState (5:Fin 6) ≠ 5 := by intro hh;rw [hh] at b;change 5=_ at b;omega
        simp [digitState,addZero,h₁,b,tag_succ]
    · right;exact ⟨0,2*numeral w,by simp;ring,rfl⟩
    · right;exact ⟨1,numeral w,by simp;ring,rfl⟩
    · right;exact ⟨0,2*numeral w+1,by simp;ring,rfl⟩

theorem automatic {m : ℕ} (hm : 0<m) (hx : m%8 ≠ 6) : FourAutomatic (phi m) := by
  obtain ⟨f,hf⟩ := profile hm hx
  refine ⟨6,5,digitState,fun s => if s=5 then phi m 0 else f s.val/2,?_⟩
  intro w
  rcases state_correct w with ⟨hz,hs⟩|⟨h,q,hn,hs⟩
  · simp [hs,hz]
  · have ht : trailingTag h<5 := by unfold trailingTag; split <;> omega
    have nne : w.foldr digitState (5:Fin 6) ≠ 5 := by intro hh;rw [hh] at hs;change 5=_ at hs;omega
    simp [nne,hs,hn,phi,hf]

end
end BaseFour
