module

public import OddPartSections

/-! Exact arithmetic certificates for sections at exponent 1023. Rows are in ascending
powers of T. Every reduction of coefficients has a polynomial congruence witness. -/

@[expose] public section

namespace OddPart
open BaseFour
local notation "T" => (Polynomial.X : P)
abbrev Rows := Row × Row

def scale (a : ℤ) (xs : Row) := xs.map (a*·)
def prodRow : Row → Row → Row
  | [], _ => []
  | a::xs, ys => plus (scale a ys) (0 :: prodRow xs ys)

theorem poly_scale (a : ℤ) (xs : Row) : poly (scale a xs) = (a:P)*poly xs := by
  induction xs with
  | nil => simp [poly,scale]
  | cons x xs ih => simp only [scale,List.map_cons,poly,Int.cast_mul] at *; rw [ih]; ring

theorem poly_prod (xs ys : Row) : poly (prodRow xs ys) = poly xs * poly ys := by
  induction xs with
  | nil => simp [poly,prodRow]
  | cons a xs ih => simp [prodRow,poly_plus,poly_scale,poly,ih]; ring

noncomputable def pack (u : Rows) : Q := ⟨poly u.1, poly u.2⟩

def mulRaw (x y : Rows) : Rows :=
  let cross := 0::scale 2 (prodRow x.2 y.2)
  (plus (prodRow x.1 y.1) (neg cross),
   plus cross (plus (prodRow x.1 y.2) (prodRow x.2 y.1)))

theorem pack_mul (x y : Rows) : pack (mulRaw x y) = pack x * pack y := by
  apply QuadraticAlgebra.ext <;> simp [mulRaw,pack,poly_plus,poly_prod,poly_neg,poly,poly_scale] <;> ring

def trim (M : ℕ) (u : Rows) : Rows := (normalize M u.1,normalize M u.2)
def mulR (M : ℕ) (u v : Rows) := trim M (mulRaw u v)

theorem trim_ok (M : ℕ) (u : Rows) : Cong M (pack u) (pack (trim M u)) := by
  obtain ⟨a,ha⟩ := norm_sound M u.1
  obtain ⟨b,hb⟩ := norm_sound M u.2
  refine ⟨⟨a,b⟩,?_⟩
  apply QuadraticAlgebra.ext <;> simp [pack,trim,ha,hb]

theorem cong_mul {R : Type*} [CommRing R] {M : ℕ} {x y u v : R}
    (hx : Cong M x u) (hy : Cong M y v) : Cong M (x*y) (u*v) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*v+u*b+M*a*b, by ring⟩

theorem mul_ok {M : ℕ} {x y : Q} {u v : Rows}
    (hx : Cong M x (pack u)) (hy : Cong M y (pack v)) :
    Cong M (x*y) (pack (mulR M u v)) := by
  apply cong_trans (cong_mul hx hy)
  rw [← pack_mul]
  apply trim_ok

def twistBase : Rows := ([-1],[1])
def twistPower (M : ℕ) : ℕ → Rows
  | 0 => ([1],[])
  | k+1 => let v := twistPower M k; mulR M (mulR M v v) twistBase

theorem pack_base : pack twistBase = W-1 := by
  have hr : (1:Q).re=1 := rfl
  have hi : (1:Q).im=0 := rfl
  apply QuadraticAlgebra.ext <;> simp [twistBase,pack,poly,W,hr,hi]

theorem twist_ok (M k : ℕ) :
    Cong M ((W-1)^(2^k-1)) (pack (twistPower M k)) := by
  induction k with
  | zero =>
    refine ⟨0,?_⟩
    apply QuadraticAlgebra.ext <;> simp [twistPower,pack,poly]
  | succ k ih =>
    have h : 0 < 2^k := by positivity
    rw [show 2^(k+1)-1=(2^k-1)+(2^k-1)+1 by rw [pow_succ]; omega, pow_succ, pow_add]
    exact mul_ok (mul_ok ih ih) ⟨0,by simp [pack_base]⟩

/-- Horner evaluation at W uses W² = 2T(W−1). -/
def horner : Row → Rows
  | [] => ([],[])
  | a::xs => let (u,v) := horner xs; let w := 0::scale 2 v
             (plus [a] (neg w), plus u w)

theorem pack_horner (xs : Row) : pack (horner xs) = reduce (poly xs) := by
  induction xs with
  | nil => apply QuadraticAlgebra.ext <;> simp [horner,pack,poly]
  | cons a xs ih =>
    rw [poly,map_add,map_intCast,map_mul,redX,← ih]
    apply QuadraticAlgebra.ext <;> simp [horner,pack,poly_plus,poly_neg,poly_scale,poly,W] <;> ring

def twisted (M : ℕ) (power : Rows) (xs : Row) := mulR M power (horner xs)
theorem twisted_ok {M : ℕ} {power : Rows} (hp : Cong M ((W-1)^1023) (pack power))
    {p : P} {xs : Row} (hx : Cong M p (poly xs)) :
    Cong M (twist p) (pack (twisted M power xs)) := by
  obtain ⟨r,hr⟩ := hx
  apply mul_ok hp
  refine ⟨reduce r,?_⟩
  rw [pack_horner,hr,map_add,map_mul,map_natCast]

def partRow (M : ℕ) (d : Bool) (z : Rows) : Row :=
  normalize M (plus (if d then [] else z.1) (0 :: z.2))

def sectionRow (M : ℕ) (d : Bool) (z : Rows) : Row :=
  let b := scale 2 z.2
  normalize M (plus z.1 (plus (0::b) (if d then [] else neg b)))

theorem part_ok {M : ℕ} {z : Q} {v : Rows} (h : Cong M z (pack v)) (d : Bool) :
    Cong M (part d z) (poly (partRow M d v)) := by
  obtain ⟨r,hr⟩ := h
  have hh : Cong M (part d z) (part d (pack v)) := by
    refine ⟨part d r,?_⟩
    rw [hr,part_add,← map_natCast (algebraMap P Q) M,part_smul]
  apply cong_trans hh
  unfold partRow
  convert norm_sound M _ using 1
  cases d <;> simp [part,pack,poly_plus,poly]

theorem section_ok {M : ℕ} {z : Q} {v : Rows} (h : Cong M z (pack v)) (d : Bool) :
    Cong M (sectionPart d z) (poly (sectionRow M d v)) := by
  obtain ⟨r,hr⟩ := h
  have hh : Cong M (sectionPart d z) (sectionPart d (pack v)) := by
    refine ⟨sectionPart d r,?_⟩
    rw [hr,section_add,← map_natCast (algebraMap P Q) M,section_smul]
  apply cong_trans hh
  unfold sectionRow
  convert norm_sound M _ using 1
  cases d <;> simp [sectionPart,pack,poly_plus,poly_neg,poly_scale,poly] <;> ring

theorem im_ok {M : ℕ} {z : Q} {v : Rows} (h : Cong M z (pack v)) :
    Cong M z.im (poly v.2) := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r.im,by simp [hr,pack]⟩

def rawDigit (M : ℕ) (power : Rows) (d : Bool) (xs : Row) :=
  partRow M d (twisted M power xs)
def unitDigit (M : ℕ) (power : Rows) (d : Bool) (xs : Row) :=
  sectionRow M d (twisted M power xs)

theorem raw_ok {M : ℕ} {power : Rows} (hp : Cong M ((W-1)^1023) (pack power))
    {p : P} {xs : Row} (hx : Cong M p (poly xs)) (d : Bool) :
    Cong M (next 1023 d p) (poly (rawDigit M power d xs)) := by
  rw [next_twist]; exact part_ok (twisted_ok hp hx) d

theorem unit_ok {M : ℕ} {power : Rows} (hp : Cong M ((W-1)^1023) (pack power))
    {p : P} {xs : Row} (hx : Cong M p (poly xs)) (d : Bool) :
    Cong M (A d p) (poly (unitDigit M power d xs)) := section_ok (twisted_ok hp hx) d

def blockRow (M : ℕ) (w : Rows) (xs : Row) :=
  unitDigit M w true (unitDigit M w true (unitDigit M w false xs))

theorem block_ok {M : ℕ} {w : Rows} (hw : Cong M ((W-1)^1023) (pack w))
    {p : P} {xs : Row} (hx : Cong M p (poly xs)) :
    Cong M (F p) (poly (blockRow M w xs)) :=
  unit_ok hw (unit_ok hw (unit_ok hw hx false) true) true

end OddPart
