/-
Copyright (c) 2026 Sarvesh Kapre. See ../RIGHTS.md.
This statement-only module shares the binary and base-four counting recurrences
from PartitionSeries and BaseFourSeries. Its six proof holes are intentional
Comparator targets. The solution and the exported proof terms are separate.
-/
import BaseFourSeries
import Mathlib.NumberTheory.Padics.PadicVal.Basic

set_option autoImplicit false

namespace OddPart
open BinaryDilation PowerSeries
noncomputable section

def series (m : ℕ) : Series := (B*Y)^m
def c (m n : ℕ) : ℤ := coeff n (series m)

def oddPartVal (a : ℤ) : ℕ := padicValInt 2 (a / (2:ℤ)^padicValInt 2 a - 1)
def u (m n : ℕ) := oddPartVal (c m n)

theorem from_product (m h n : ℕ) (hn : n < 2^h) :
    c m n = coeff n (product m h * Y^m) := by sorry

theorem exact_values_recur (v N : ℕ) (hv : 12 ≤ v) :
    ∃ n ≥ N, 0<n ∧ padicValInt 2 (c 1023 n)=11 ∧ u 1023 n=v := by sorry

end
end OddPart

namespace Publication
noncomputable section

def publishedU (m n : ℕ) : WithTop ℕ :=
  let a := OddPart.c m n
  let d := a / (2:ℤ) ^ padicValInt 2 a - 1
  if d=0 then ⊤ else (padicValInt 2 d : ℕ)

theorem finite_witnesses (v N : ℕ) (hv : 12≤v) :
    ∃ n ≥ N, 0<n ∧ publishedU 1023 n = (v : WithTop ℕ) := by sorry

end
end Publication

namespace BaseFour
open BinaryDilation PowerSeries
noncomputable section

local notation "dilate" => (expand (R:=ℤ) 4 (by decide))

def finiteProduct (c : ℕ) : ℕ → Series
  | 0 => 1
  | h+1 => dilate (finiteProduct c h)*Y^c

def v₂ (z : ℤ) := padicValInt 2 z
def phi (m n : ℕ) := v₂ (S m n) / 2

def numeral : List (Fin 4) → ℕ := List.foldr (fun d n => 4*n+d.val) 0

def FourAutomatic (f : ℕ → ℕ) : Prop :=
  ∃ (size : ℕ) (initial : Fin size) (step : Fin 4 → Fin size → Fin size)
    (out : Fin size → ℕ), ∀ w, out (w.foldr step initial) = f (numeral w)

def a (n : ℕ) := phi 1 (n+1)
def b (n : ℕ) := phi 2 (n+1)

def PartThree :=
  a 0=1 ∧ a 7=1 ∧ a 1=0 ∧ a 3=0 ∧ ∀ n,
    a (4*n+2)=a (4*n) ∧ a (8*n+5)=a (4*n+1) ∧
    a (8*n+3)=a (4*n+1) ∧ a (8*n+1)=a (4*n+1) ∧
    a (16*n+7)=a (2*n) ∧ a (16*n+15)=a n

def PartFour :=
  b 0=1 ∧ b 1=1 ∧ b 3=2 ∧ ∀ n,
    b (4*n+2)=b (4*n) ∧ b (4*n+1)=b (4*n) ∧ b (8*n+7)=b (2*n+1) ∧
    b (16*n+11)=b (8*n+3) ∧ b (16*n+3)=b (8*n+3)

theorem S_from_Euler_product (m n h : ℕ) (hn : n<4^h) :
    S m n = coeff n (Y^m * finiteProduct (3*m) h) := by sorry

theorem four_dvd_iff {m : ℕ} (hm : 0<m) (n k : ℕ) :
    (4:ℤ)^k ∣ S m n ↔ k ≤ phi m n := by sorry

theorem conjecture_6_6 :
    (∀ m : ℕ, m%8=6 → ∀ B, ∃ n>0, B<phi m n) ∧
    (∀ m : ℕ, 0<m → m%8≠6 → FourAutomatic (phi m)) ∧
    PartThree ∧ PartFour ∧
    (∀ s n : ℕ, 2≤s → 0<n →
      v₂ (S (2^s) n) = s+1+v₂ ((2*n:ℕ):ℤ)%2 ∧
      phi (2^s) n = (s+1)/2 + ((s+1)*v₂ ((2*n:ℕ):ℤ))%2) ∧
    (∀ s m n : ℕ, 3≤s → phi (2^s*m+2^(s-1)) n = phi (2^(s-1)) n) := by sorry

end
end BaseFour
