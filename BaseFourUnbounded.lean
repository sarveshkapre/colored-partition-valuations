module

public import BaseFourReflect

@[expose] public section

namespace BaseFour
open BinaryDilation
local notation "T" => (Polynomial.X : P)

theorem step_period (e : ℕ) (d : Bool) (p : P) :
    Cong 32 (next e d p) (next (e%32) d p) := by
  have h₂ : (W-1)^2 = 1+2*(algebraMap P Q T*(W-1)-W) := by
    have h := W_sq
    simp only [map_mul,map_ofNat] at h
    linear_combination h
  have sqLift {k : ℕ} {a z : Q} (h : a = 1+2*(k:Q)*z) :
      a^2 = 1+2*(2*k:ℕ)*(z+(k:Q)*z^2) := by rw [h]; push_cast; ring
  obtain ⟨v,hv⟩ : ∃ v : Q, (W-1)^32 = 1+32*v := by
    let u := algebraMap P Q T*(W-1)-W
    have h1 : (W-1)^2 = 1+2*(1:Q)*u := by simpa [u] using h₂
    have h2 := sqLift h1
    have h3 := sqLift (k:=2) h2
    have h4 := sqLift (k:=4) h3
    have h5 := sqLift (k:=8) h4
    norm_num [←pow_mul] at h5
    exact ⟨_,h5⟩
  have hp (j : ℕ) : ∃ v : Q, ((W-1)^32)^j = 1+32*v := by
    induction j with
    | zero => exact ⟨0,by ring⟩
    | succ j ih =>
      obtain ⟨b,hb⟩ := ih
      exact ⟨b+v+32*b*v,by rw [pow_succ,hb,hv]; ring⟩
  obtain ⟨w,hw⟩ := hp (e/32)
  let u := (W-1)^(e%32)*reduce p
  have hj : (W-1)^e*reduce p = u+algebraMap P Q 32*(u*w) := by
    conv_lhs => rw [show e = e%32 + 32*(e/32) by omega,pow_add,pow_mul,hw]
    simp [u,map_ofNat]; ring
  refine ⟨part d (u*w),?_⟩
  simp only [next,map_mul,map_pow,map_sub,map_one,redX,hj,part_add,part_smul]
  rfl

def seedWord (m : ℕ) : List Bool :=
  if m%16=6 then [false,false,false,false,true,true] else [false,false,true,true]

noncomputable def walk (m : ℕ) : Bool → P → List Bool → P
  | _,p,[] => p
  | b,p,d::ds => walk m (!b) (next (exponent m b) d p) ds

def rows (r : ℕ) : Bool → Row → List Bool → Row
  | _,v,[] => v
  | b,v,d::ds => rows r (!b) (stepRow 32 ((exponent r b)%32) d v) ds

theorem rows_sound (m : ℕ) (ds : List Bool) (b : Bool) (p : P) (v : Row)
    (hv : Cong 32 p (poly v)) :
    Cong 32 (walk m b p ds) (poly (rows (m%32) b v ds)) := by
  induction ds generalizing b p v with
  | nil => exact hv
  | cons d ds ih =>
    apply ih
    have h : exponent m b % 32 = exponent (m%32) b % 32 := by cases b <;> simp [exponent] <;> omega
    exact cong_trans (step_period _ _ _) ((h ▸ next_cong hv d) |> fun g =>
      cong_trans g (step_sound _ _ _ _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem fourSeedCases (r : Fin 32) (h : r.val%8=6) :
    rows r false [1] (seedWord r) = [0,0,16] := by
  revert h; fin_cases r <;> decide +kernel

theorem seed_shape (m : ℕ) (hm : m%8=6) :
    ∃ h : P, walk m false 1 (seedWord m) = 16*(T*(T+2*h)) := by
  have w : seedWord m = seedWord (m%32) := by unfold seedWord; rw [Nat.mod_mod_of_dvd m (by decide : 16 ∣ 32)]
  have hs := rows_sound m (seedWord m) false 1 [1] ⟨0,by simp [poly]⟩
  rw [w,fourSeedCases ⟨m%32,by omega⟩ (by simp; omega),←w] at hs
  obtain ⟨r,hr⟩ := hs
  have hc : (walk m false 1 (seedWord m)).coeff 0 = 0 := by
    unfold seedWord
    have hz (e : ℕ) (p : P) : (next e true p).coeff 0 = 0 := by simp [next,part]
    split <;> apply hz
  rw [hr] at hc
  simp [poly] at hc
  have hr₀ := r.X_mul_divX_add
  rw [show r.coeff 0 = 0 by omega] at hr₀
  simp at hr₀
  exact ⟨r.divX,by rw [hr]; simp [poly]; linear_combination -32*hr₀⟩

def index (ds : List Bool) (n : ℕ) := ds.foldr (fun d v => 2*v+d.toNat) n
def endPhase (b : Bool) (ds : List Bool) := ds.foldl (fun p _ => !p) b

theorem word_output (m : ℕ) (ds : List Bool) (b : Bool) (p : P) (n : ℕ) :
    output m b p (index ds n) = output m (endPhase b ds) (walk m b p ds) n := by
  induction ds generalizing b p with
  | nil => rfl
  | cons d ds ih => exact (digit_output _ _ _ _ _).trans (ih _ _)

theorem unbounded (m : ℕ) (hm : m%8=6) (k : ℕ) :
    ∃ n > 0, (4:ℤ)^k ∣ S m n := by
  obtain ⟨h,hh⟩ := seed_shape m hm
  obtain ⟨n,c,hc⟩ := lift_all m (even_iff_two_dvd.mpr (by omega)) (2*k)
    (endPhase false (seedWord m)) h
  refine ⟨index (seedWord m) n,?_,16*c,?_⟩
  · unfold seedWord; split <;> simp [index,Bool.toNat] <;> omega
  have hw := word_output m (seedWord m) false 1 n
  rw [hh] at hw
  change PowerSeries.coeff _ (D m) = _
  change PowerSeries.coeff _ (val 1 * D m) = _ at hw
  rw [map_one,one_mul] at hw
  rw [hw]
  have hk : (2:ℤ)^(2*k)=4^k := by rw [pow_mul]; norm_num
  rw [hk] at hc
  have ha (p : P) : output m (endPhase false (seedWord m)) (16*p) n =
      16*output m (endPhase false (seedWord m)) p n := by
    have h16 : (16:P) = 2*2*2*2 := by norm_num
    rw [h16]; simp only [mul_assoc,output_double]; ring
  rw [ha,hc]; ring

#print axioms unbounded
end BaseFour
