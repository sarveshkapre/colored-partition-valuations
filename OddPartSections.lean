module

public import BaseFourReflect

/-! Sections of the doubled-one binary partition product at the fixed parameter 1023. -/

@[expose] public section

namespace OddPart
open BaseFour BinaryDilation PowerSeries
noncomputable section
local notation "T" => (Polynomial.X : P)

def series (m : ℕ) : Series := (B*Y)^m
def c (m n : ℕ) : ℤ := coeff n (series m)

/-- In every degree the defining Euler product stabilizes after finitely many part sizes.
The last factor supplies the second set of colors for ones. -/
theorem from_product (m h n : ℕ) (hn : n < 2^h) :
    c m n = coeff n (product m h * Y^m) := by
  simp only [c,series,mul_pow,coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hs := Finset.mem_antidiagonal.mp hij
  rw [← count_from_product m h ij.1 (by omega)]
  rfl

theorem series_dilate (m : ℕ) : series m = H^m * expand₂ (series m) := by
  have h : B*Y = H*expand₂ (B*Y) := by
    conv_lhs => rw [B_dilate]
    rw [map_mul]
    linear_combination (expand₂ B)*squareY
  simp only [series, map_pow, ← mul_pow,h.symm]

def out (p : P) (n : ℕ) := coeff n (val p * series 1023)

theorem digit (d : Bool) (p : P) (n : ℕ) :
    out p (2*n+d.toNat) = out (next 1023 d p) n := by
  unfold out
  nth_rw 1 [series_dilate]
  let q := (T-1)^1023*p
  have h : val p*(H^1023*expand₂ (series 1023)) = val q * expand₂ (series 1023) := by
    simp only [q,H,map_mul,map_sub,map_pow,map_one,valX]; ac_rfl
  rw [h,split_val q,add_mul]
  rw [show expand₂ (val (part true (reduce q))) * PowerSeries.X * expand₂ (series 1023) =
           (expand₂ (val (part true (reduce q))) * expand₂ (series 1023)) * PowerSeries.X by ring,
      ← map_mul, ← map_mul, coeff_split]
  cases d <;> rfl

def E : P →+* ℤ := Polynomial.evalRingHom 2

theorem out_zero (p : P) : out p 0 = E p := by
  have hy : constantCoeff Y = 1 := by rw [← coeff_zero_eq_constantCoeff, coeff_Y]
  have hb : constantCoeff B = 1 := by rw [← coeff_zero_eq_constantCoeff, coeff_B, binary]
  have hv : (constantCoeff (R := ℤ)).comp val = E := by
    apply Polynomial.ringHom_ext
    · intro z; simp [val,E]
    · simp [E,hy]; exact map_ofNat _ _
  simpa [out,series,hy,hb] using DFunLike.congr_fun hv p

def twist (p : P) := (W-1)^1023 * reduce p
def sectionPart (d : Bool) (z : Q) : P :=
  z.re + (if d then 2*T else 2*T-2)*z.im
def A (d : Bool) (p : P) := sectionPart d (twist p)
def F (p : P) := A true (A true (A false p))

theorem next_twist (d : Bool) (p : P) : next 1023 d p = part d (twist p) := by
  simp only [next,twist,map_mul,map_pow,map_sub,redX,map_one]

theorem section_add (d : Bool) (x y : Q) :
    sectionPart d (x+y)=sectionPart d x+sectionPart d y := by
  cases d <;> simp [sectionPart] <;> ring

theorem section_smul (d : Bool) (p : P) (z : Q) :
    sectionPart d (algebraMap P Q p * z) = p*sectionPart d z := by
  cases d <;> simp [sectionPart] <;> ring

theorem next_T (d : Bool) (p : P) : next 1023 d (T*p) = T*A d p := by
  rw [next_twist,twist,map_mul,redX, mul_left_comm]
  change part d (W * twist p) = T * sectionPart d (twist p)
  cases d <;> simp [W,part,sectionPart]; ring

theorem A_add (d : Bool) (p q : P) : A d (p+q) = A d p + A d q := by
  simp only [A,twist,map_add,mul_add,section_add]

theorem A_scalar (d : Bool) (z : ℤ) (p : P) : A d ((z:P)*p) = (z:P)*A d p := by
  have h : twist ((z:P)*p) = algebraMap P Q (z:P) * twist p := by
    simp only [twist,map_mul,map_intCast]; exact mul_left_comm _ _ _
  rw [A,h,section_smul]; rfl

theorem F_add (p q : P) : F (p+q) = F p + F q := by simp only [F,A_add]
theorem F_scalar (z : ℤ) (p : P) : F ((z:P)*p) = (z:P)*F p := by simp only [F,A_scalar]

theorem digit0 (p : P) (i : ℕ) : out p (2*i+0) = out (next 1023 false p) i := digit false p i
theorem digit1 (p : P) (i : ℕ) : out p (2*i+1) = out (next 1023 true p) i := digit true p i

def preSeed := next 1023 false (next 1023 false (next 1023 false
    (next 1023 true (next 1023 false 1))))
def seed := (twist preSeed).im

theorem seed_out (n : ℕ) : c 1023 (64*n+34) = out (T*seed) n := by
  have h : c 1023 (64*n+34) = out 1 (64*n+34) := by simp [c,out]
  rw [h]
  rw [show 64*n+34=2*(2*(2*(2*(2*(2*n+1)+0)+0)+0)+1)+0 by omega,
      digit0,digit1,digit0,digit0,digit0,digit1]
  rw [next_twist]; rfl

def blockIndex : ℕ → ℕ
  | 0 => 0
  | j+1 => 8*blockIndex j + 6
def index (j : ℕ) := 64*blockIndex j + 34

theorem block_out (p : P) (n : ℕ) : out (T*p) (8*n+6) = out (T*F p) n := by
  rw [show 8*n+6=2*(2*(2*n+1)+1)+0 by omega,digit0,next_T,digit1,next_T,digit1,next_T]
  rfl

theorem counts (j : ℕ) : c 1023 (index j) = 2*E (F^[j] seed) := by
  have h (p : P) : out (T*p) (blockIndex j) = 2*E (F^[j] p) := by
    induction j generalizing p with
    | zero => simp [blockIndex,out_zero,E]
    | succ j ih => rw [blockIndex,block_out,ih,Function.iterate_succ_apply]
  exact (seed_out _).trans (h _)

end
end OddPart
