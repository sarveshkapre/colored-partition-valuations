module

public import UlasZmijaConjecture65

/-! Transport from the natural-valued Mathlib convention at zero to the paper's extended valuation. -/

@[expose] public section

namespace Publication
noncomputable section
def publishedU (m n : ℕ) : WithTop ℕ :=
  let a := OddPart.c m n
  let d := a / (2:ℤ) ^ padicValInt 2 a - 1
  if d=0 then ⊤ else (padicValInt 2 d : ℕ)

theorem finite_witnesses (v N : ℕ) (hv : 12≤v) :
    ∃ n ≥ N, 0<n ∧ publishedU 1023 n = (v : WithTop ℕ) := by
  obtain ⟨n,hN,hn,_,hu⟩ := OddPart.exact_values_recur v N hv
  let a := OddPart.c 1023 n
  let d := a / (2:ℤ)^padicValInt 2 a-1
  change padicValInt 2 d=v at hu
  have hd : d≠0 := by
    intro hz
    rw [hz,padicValInt.zero] at hu
    omega
  refine ⟨n,hN,hn,?_⟩
  change (if d=0 then ⊤ else (↑(padicValInt 2 d) : WithTop ℕ))=↑v
  rw [if_neg hd,hu]

end
end Publication
