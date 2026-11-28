module

public import OddPartCertificates
public import OddPartLifting

/-! The three-bit block is projection to the value at T=2 modulo four. -/

@[expose] public section

namespace OddPart
open BaseFour
noncomputable section
local notation "T" => (Polynomial.X : P)

private def Good (p : P) := Cong 4 (F p) (E p : P)

private theorem good_add {p q : P} (hp : Good p) (hq : Good q) : Good (p+q) := by
  obtain ⟨r,hr⟩ := hp
  obtain ⟨s,hs⟩ := hq
  exact ⟨r+s,by rw [F_add,hr,hs,map_add]; push_cast; ring⟩

private theorem good_scale (a : ℤ) {p : P} (hp : Good p) : Good ((a:P)*p) := by
  obtain ⟨r,hr⟩ := hp
  refine ⟨(a:P)*r,?_⟩
  rw [F_scalar,hr,map_mul,map_intCast]
  push_cast; ring

private theorem good_high (r : P) : Good (T^4*r) := by
  let z : Q := (algebraMap P Q T)^2*(W-1)^2
  have h4 : W^4 = (4:Q)*z := by
    rw [show W^4=(W^2)^2 by ring,W_sq]
    simp only [z,map_mul,map_ofNat]; ring
  have ht : twist (T^4*r) = algebraMap P Q 4 * (z*twist r) := by
    have rearrange (a b c d : Q) : a*(b*c*d) = b*(c*(a*d)) := by ring
    simp only [twist,map_mul,map_pow,redX,map_ofNat,h4]
    exact rearrange _ _ _ _
  let v := sectionPart false (z*twist r)
  have ha : A false (T^4*r) = ((4:ℤ):P)*v := by
    rw [A,ht,section_smul]; rfl
  refine ⟨A true (A true v)-4*(E r:P),?_⟩
  simp only [F,ha,A_scalar]
  have he : E (T^4*r)=16*E r := by simp [E]
  rw [he]; push_cast; ring

theorem block_projection : Projection := by
  have h0 : Good (T^0) := by simpa [Good,E,poly] using basis0
  have h1 : Good (T^1) := by simpa [Good,E,poly] using basis1
  have h2 : Good (T^2) := by
    obtain ⟨r,hr⟩ := basis2
    refine ⟨r-1,?_⟩
    rw [hr]; simp [E,poly]; ring
  have h3 : Good (T^3) := by
    obtain ⟨r,hr⟩ := basis3
    refine ⟨r-2,?_⟩
    rw [hr]; simp [E,poly]; ring
  intro p
  have split (f : P) : T*f.divX+(f.coeff 0 : P)=f := f.X_mul_divX_add
  let a := p.coeff 0
  let b := p.divX.coeff 0
  let c := p.divX.divX.coeff 0
  let d := p.divX.divX.divX.coeff 0
  let r := p.divX.divX.divX.divX
  have he : p=(a:P)*T^0+(b:P)*T^1+(c:P)*T^2+(d:P)*T^3+T^4*r := by
    dsimp [a,b,c,d,r]
    linear_combination -(split p)-T*(split p.divX)-T^2*(split p.divX.divX)-T^3*(split p.divX.divX.divX)
  change Good p
  rw [he]
  exact good_add (good_add (good_add (good_add (good_scale a h0) (good_scale b h1))
    (good_scale c h2)) (good_scale d h3)) (good_high r)

theorem seed_difference : ∃ w : P, Odd (E w) ∧ F seed=seed+(↑((2:ℤ)^22):P)*w := by
  obtain ⟨r,hr⟩ := seed_ok
  obtain ⟨s,hs⟩ := next_seed_ok
  have hd : poly nextResidue = poly seedResidue + 4194304 := by
    simp [nextResidue,seedResidue,poly]; ring
  refine ⟨1+4*(s-r),⟨2*(E s-E r),?_⟩,?_⟩
  · simp only [map_add,map_one,map_mul,map_ofNat,map_sub]; ring
  · rw [hs,hr,hd]; norm_num; ring

theorem seed_evaluation : Cong 16777216 (E seed) 8389632 := by
  obtain ⟨r,hr⟩ := seed_ok
  have he : E (poly seedResidue) = 1098908672 := by norm_num [seedResidue,poly,E]
  refine ⟨(1098908672-8389632)/16777216+E r,?_⟩
  rw [hr,map_add,map_mul,map_natCast,he]; norm_num; ring

end
end OddPart
