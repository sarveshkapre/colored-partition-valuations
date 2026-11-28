module

public import BaseFourDigits

@[expose] public section

namespace BaseFour
open BinaryDilation
noncomputable section
local notation "T" => (Polynomial.X : P)
local notation "K(" x ")" => (algebraMap P Q x)

def Shape (p : P) := ∃ (a b c : ℤ) (r : P),
    p = 2*a+(1+2*b)*T+2*c*T^2+T^3*r

theorem shape_start (h : P) : Shape (T+2*h) := by
  refine ⟨h.coeff 0,h.divX.coeff 0,h.divX.divX.coeff 0,2*h.divX.divX.divX,?_⟩
  have h₀ := h.X_mul_divX_add
  have h₁ := h.divX.X_mul_divX_add
  have h₂ := h.divX.divX.X_mul_divX_add
  change T*h.divX + (h.coeff 0 : P) = h at h₀
  change T*h.divX.divX + (h.divX.coeff 0 : P) = h.divX at h₁
  change T*h.divX.divX.divX + (h.divX.divX.coeff 0 : P) = h.divX.divX at h₂
  linear_combination -2*h₀ -2*T*h₁ -2*T^2*h₂

theorem shape_square {p : P} (hp : Shape p) : Shape ((T-1)^2*p) := by
  obtain ⟨a,b,c,r,rfl⟩ := hp
  refine ⟨a,b-2*a,c-1-2*b+a,(T-1)^2*r+(1+2*(b:P))-4*c+2*c*T,?_⟩
  push_cast
  ring

theorem shape_even (e : ℕ) (he : Even e) (h : P) : Shape ((T-1)^e*(T+2*h)) := by
  obtain ⟨u,rfl⟩ := he
  induction u with
  | zero => simpa using shape_start h
  | succ u ih =>
    convert shape_square ih using 1
    rw [show u+1+(u+1) = 2+(u+u) by omega,pow_add]; ring

theorem W_sq : W^2 = K(2*T)*(W-1) := by
  apply QuadraticAlgebra.ext <;> simp [W,pow_two] <;> first | rfl | ring

theorem part_add (d : Bool) (z w : Q) : part d (z+w) = part d z + part d w := by
  cases d <;> simp [part] <;> ring

theorem part_smul (d : Bool) (p : P) (z : Q) : part d (K(p)*z) = p*part d z := by
  cases d <;> simp [part] <;> ring

theorem lift_section {q : P} (hq : Shape q) :
    ∃ (d : Bool) (h : P), part d (reduce (T*q)) = 2*T*(T+2*h) := by
  obtain ⟨a,b,c,r,rfl⟩ := hq
  let z := reduce r
  let high : Q := K((c:P))*(W-1)*W + K(T)*(W-1)^2*z
  have hr : reduce (T*(2*(a:P)+(1+2*(b:P))*T+2*(c:P)*T^2+T^3*r)) =
      K(2*(a:P))*W + K(1+2*(b:P))*W^2 + K(4*T)*high := by
    simp only [map_mul,map_add,map_pow,map_intCast,map_ofNat,map_one,redX, high,z]
    have h₂ := W_sq
    have h₃ := congrArg (fun s : Q => s*W) h₂
    have h₄ := congrArg (fun s : Q => s^2) h₂
    change W^2*W = (K(2*T)*(W-1))*W at h₃
    change (W^2)^2 = (K(2*T)*(W-1))^2 at h₄
    simp only [map_mul,map_ofNat] at h₂ h₃ h₄
    linear_combination 2*(c:Q)*h₃ + reduce r*h₄
  have hw (d : Bool) : part d W = T := by cases d <;> simp [part,W]
  have hw₂ (d : Bool) : part d (W^2) = if d then 2*T^2 else 2*T*(T-1) := by
    cases d <;> simp [part,W,pow_two] <;> ring
  rcases Int.even_or_odd a with ⟨k,hk⟩ | ⟨k,hk⟩
  · refine ⟨true,(k:P)+(b:P)*T+part true high,?_⟩
    rw [hr,part_add,part_add,part_smul,part_smul,part_smul,hw,hw₂,hk]
    push_cast; simp; ring
  · refine ⟨false,(k:P)+(b:P)*(T-1)+part false high,?_⟩
    rw [hr,part_add,part_add,part_smul,part_smul,part_smul,hw,hw₂,hk]
    push_cast; ring

theorem next_lift (e : ℕ) (he : Even e) (h : P) :
    ∃ d h', next e d (T*(T+2*h)) = 2*(T*(T+2*h')) := by
  obtain ⟨d,h',hh⟩ := lift_section (shape_even e he h)
  refine ⟨d,h',?_⟩
  rw [next,show (T-1)^e*(T*(T+2*h)) = T*((T-1)^e*(T+2*h)) by ring,hh]; ring

theorem output_double (m : ℕ) (phase : Bool) (p : P) (n : ℕ) :
    output m phase (2*p) n = 2*output m phase p n := by
  simp only [output,map_mul,map_ofNat,two_mul,add_mul,map_add]

/-- At every requested precision, some suffix of an arbitrary normalized state
has an actual partition-series coefficient divisible by that power of two. -/
theorem lift_all (m : ℕ) (hm : Even m) (k : ℕ) (phase : Bool) (h : P) :
    ∃ n : ℕ, (2:ℤ)^k ∣ output m phase (T*(T+2*h)) n := by
  induction k generalizing phase h with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    have he : Even (exponent m phase) := by cases phase <;> simp [exponent,hm]
    obtain ⟨d,h',hd⟩ := next_lift _ he h
    obtain ⟨n,c,hc⟩ := ih (!phase) h'
    refine ⟨2*n+d.toNat,c,?_⟩
    rw [digit_output,hd,output_double,hc,pow_succ]; ring

end
end BaseFour
