module

public import BaseFourLift

@[expose] public section

namespace BaseFour
local notation "T" => (Polynomial.X : P)
abbrev Row := List ℤ
noncomputable def poly : Row → P
  | [] => 0
  | a::as => (a:P)+Polynomial.X*poly as

def plus : Row → Row → Row
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y)::plus xs ys

def neg (xs : Row) := xs.map (-·)
theorem poly_plus (xs ys : Row) : poly (plus xs ys) = poly xs + poly ys := by
  induction xs generalizing ys with
  | nil => simp [poly,plus]
  | cons a xs ih => cases ys <;> simp [poly,plus,ih] <;> ring

theorem poly_neg (xs : Row) : poly (neg xs) = -poly xs := by
  induction xs with
  | nil => simp [poly,neg]
  | cons a xs ih => simp [neg,poly] at *; rw [ih]; ring

def consNZ (a : ℤ) (xs : Row) : Row := if a = 0 ∧ xs = [] then [] else a::xs
theorem poly_consNZ (a : ℤ) (xs : Row) : poly (consNZ a xs) = a+T*poly xs := by
  unfold consNZ
  split_ifs with h
  · simp [h.1,h.2,poly]
  · rfl

def normalize (M : ℕ) : Row → Row
  | [] => []
  | a::as => consNZ (a % M) (normalize M as)

def Cong {R : Type*} [CommRing R] (M : ℕ) (a b : R) := ∃ r, a=b+M*r
theorem norm_sound (M : ℕ) (xs : Row) : Cong M (poly xs) (poly (normalize M xs)) := by
  induction xs with
  | nil => exact ⟨0,by simp [normalize]⟩
  | cons a xs ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨((a / M : ℤ):P)+T*r,?_⟩
    rw [normalize,poly_consNZ,poly,hr]
    have ha := congrArg (fun x : ℤ => (x:P)) (Int.emod_add_mul_ediv a M)
    push_cast at ha
    linear_combination -ha

-- Components are the even and odd sections in the variable 2/(1-x).
def timesT (u : Row × Row) : Row × Row :=
  let both := 0 :: plus u.1 u.2
  (plus both (neg (plus u.2 u.2)), both)

def splitRow : Row → Row × Row
  | [] => ([],[])
  | a::xs => let v := timesT (splitRow xs); (plus [a] v.1, v.2)

def timesH (u : Row × Row) : Row × Row :=
  let v := timesT u
  (plus v.1 (neg u.1), plus v.2 (neg u.2))

def stepRow (M e : ℕ) (d : Bool) (xs : Row) : Row :=
  let v := timesH^[e] (splitRow xs)
  normalize M (if d then v.2 else v.1)

def PairRep (z : Q) (u : Row × Row) :=
    part false z = poly u.1 ∧ part true z = poly u.2

theorem repT {z : Q} {u : Row × Row} (hu : PairRep z u) :
    PairRep (W*z) (timesT u) := by
  rcases hu with ⟨h₀,h₁⟩
  dsimp [part] at h₀ h₁
  simp only [PairRep,timesT,poly_plus,poly_neg,poly,Int.cast_zero,zero_add,←h₀,←h₁]
  dsimp [part,W]
  constructor <;> ring

theorem repSplit (xs : Row) : PairRep (reduce (poly xs)) (splitRow xs) := by
  induction xs with
  | nil => simp [poly,splitRow,PairRep,part]
  | cons a xs ih =>
    obtain ⟨h₀,h₁⟩ := repT ih
    simp only [poly,splitRow,map_add,map_mul,map_intCast,redX,PairRep,part_add,poly_plus]
    simp [part] at h₀ h₁ ⊢
    exact ⟨by rw [h₀],h₁⟩

theorem repH {z : Q} {u : Row × Row} (hu : PairRep z u) :
    PairRep ((W-1)*z) (timesH u) := by
  obtain ⟨h₀,h₁⟩ := repT hu
  rcases hu with ⟨a,b⟩
  simp only [PairRep,timesH,poly_plus,poly_neg,←a,←b,←h₀,←h₁,part,sub_mul,one_mul]
  constructor <;> simp <;> ring

theorem repPow (e : ℕ) (xs : Row) :
    PairRep ((W-1)^e*reduce (poly xs)) (timesH^[e] (splitRow xs)) := by
  induction e with
  | zero => simpa using repSplit xs
  | succ e ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    simpa only [mul_assoc] using repH ih

theorem step_sound (M e : ℕ) (d : Bool) (xs : Row) :
    Cong M (next e d (poly xs)) (poly (stepRow M e d xs)) := by
  obtain ⟨h₀,h₁⟩ := repPow e xs
  unfold next stepRow
  simp only [map_mul,map_pow,map_sub,redX,map_one]
  cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true,h₀,h₁] <;> apply norm_sound

theorem next_cong {M e : ℕ} {p q : P} (h : Cong M p q) (d : Bool) :
    Cong M (next e d p) (next e d q) := by
  obtain ⟨r,rfl⟩ := h
  refine ⟨next e d r,?_⟩
  simp only [next,mul_add,map_add,part_add]
  have hr : reduce ((T-1)^e*((M:P)*r)) =
      algebraMap P Q (M:P) * reduce ((T-1)^e*r) := by simp; ring
  rw [hr,part_smul]

theorem cong_trans {R : Type*} [CommRing R] {M : ℕ} {a b c : R}
    (h : Cong M a b) (g : Cong M b c) : Cong M a c := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := g
  exact ⟨r+s, by rw [hr,hs]; ring⟩

end BaseFour
