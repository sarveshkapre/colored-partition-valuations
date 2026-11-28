module

public import OddPartSections

/-! Each doubling of a block period gives a difference with one more factor of two.
The argument takes place in integer polynomials at every stage. -/

@[expose] public section

namespace OddPart
open BaseFour
noncomputable section

def orbit (j : ℕ) (p : P) := F^[j] p

theorem orbit_zero (p : P) : orbit 0 p = p := rfl
theorem orbit_succ (j : ℕ) (p : P) : orbit (j+1) p = F (orbit j p) :=
  Function.iterate_succ_apply' F j p
theorem orbit_sum (i j : ℕ) (p : P) : orbit (i+j) p = orbit i (orbit j p) :=
  Function.iterate_add_apply F i j p
theorem orbit_lin (j : ℕ) (x y : P) (a : ℤ) :
    orbit j (x+(a:P)*y) = orbit j x + (a:P)*orbit j y := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [orbit_succ,ih,F_add,F_scalar]

def Projection := ∀ p : P, Cong 4 (F p) (E p : P)

theorem eval_step (hp : Projection) (p : P) : ∃ z : ℤ, E (F p) = E p + 4*z := by
  obtain ⟨r,hr⟩ := hp p
  exact ⟨E r,by rw [hr]; simp only [map_add,map_mul,map_intCast,map_natCast,Int.cast_id]; norm_num⟩

theorem eval_iter (hp : Projection) (j : ℕ) (p : P) :
    ∃ z : ℤ, E (orbit j p) = E p + 4*z := by
  induction j with
  | zero => exact ⟨0,by simp [orbit_zero]⟩
  | succ j ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := eval_step hp (orbit j p)
    exact ⟨a+b,by rw [orbit_succ,hb,ha]; ring⟩

theorem project_iter (hp : Projection) (j : ℕ) (p : P) :
    Cong 4 (F (orbit j p)) (E p : P) := by
  obtain ⟨r,hr⟩ := hp (orbit j p)
  obtain ⟨a,ha⟩ := eval_iter hp j p
  exact ⟨(a:P)+r,by rw [hr,ha]; push_cast; ring⟩

/-- A period and a starting index whose normalized vector difference has odd evaluation. -/
def PeriodAt (q : P) (b : ℕ) := ∃ (N L : ℕ) (w : P), 0 < L ∧
  orbit (N+L) q = orbit N q + (↑((2:ℤ)^b) : P)*w ∧ Odd (E w)

theorem double_period {q : P} {b : ℕ} (hp : Projection) (h : PeriodAt q b) :
    PeriodAt q (b+1) := by
  obtain ⟨N,L,w,hL,hw,hwodd⟩ := h
  have shift (i : ℕ) :
      orbit (i+(N+L)) q = orbit (i+N) q + (↑((2:ℤ)^b) : P)*orbit i w := by
    rw [orbit_sum i (N+L),hw,orbit_lin,← orbit_sum]
  have h1 := shift 1
  have h2 := shift (1+L)
  rw [show 1+L+N=1+(N+L) by omega,h1] at h2
  obtain ⟨r,hr⟩ := hp w
  obtain ⟨s,hs⟩ := project_iter hp L w
  have h1w : orbit 1 w=F w := rfl
  have h2w : orbit (1+L) w=F (orbit L w) := by rw [Nat.add_comm,orbit_succ]
  refine ⟨1+N,L+L,(E w:P)+2*(r+s),by omega,?_,?_⟩
  · rw [show 1+N+(L+L)=1+L+(N+L) by omega,h2,h1w,h2w,hr,hs,pow_succ]
    push_cast; ring
  · obtain ⟨a,ha⟩ := hwodd
    refine ⟨a+E r+E s,?_⟩
    simp only [map_add,map_mul,map_ofNat,map_intCast,Int.cast_id,ha]; ring

theorem period_all {q : P} (hp : Projection) (hi : PeriodAt q 22) (t : ℕ) :
    PeriodAt q (22+t) := by
  induction t with
  | zero => exact hi
  | succ t ih => exact double_period hp ih

theorem eventual_difference {q : P} {b : ℕ} (hp : Projection) (h : PeriodAt q b) :
    ∃ N L : ℕ, 0<L ∧ ∀ j ≥ N, ∃ a : ℤ, Odd a ∧
      E (orbit (j+L) q) = E (orbit j q)+(2:ℤ)^b*a := by
  obtain ⟨N,L,w,hL,hw,⟨z,hz⟩⟩ := h
  refine ⟨N,L,hL,?_⟩
  intro j hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  have he : orbit (N+i+L) q = orbit (N+i) q + (↑((2:ℤ)^b) : P)*orbit i w := by
    rw [show N+i+L=i+(N+L) by omega,orbit_sum i (N+L),hw,orbit_lin,← orbit_sum,Nat.add_comm i N]
  obtain ⟨a,ha⟩ := eval_iter hp i w
  refine ⟨E (orbit i w),⟨z+2*a,by rw [ha,hz]; ring⟩,?_⟩
  rw [he]; simp only [map_add,map_mul,map_intCast,Int.cast_id]

/-- Every block lies in the starting residue class. -/
theorem initial_hits {q w : P} (hi : F q=q+(↑((2:ℤ)^22) : P)*w)
    (hq : Cong (2^22) (E q) 1024) (j : ℕ) :
    Cong (2^22) (E (orbit j q)) 1024 := by
  induction j with
  | zero => exact hq
  | succ j ih =>
    obtain ⟨a,ha⟩ := ih
    have h : orbit (j+1) q = orbit j (F q) := Function.iterate_succ_apply F j q
    refine ⟨a+E (orbit j w),?_⟩
    rw [h,hi,orbit_lin,map_add,map_mul,map_intCast,ha]
    norm_num; ring

def Hits (q : P) (b : ℕ) := ∀ K : ℕ, ∃ j ≥ K, ∃ d : ℤ,
  E (orbit j q) = 1024 + (2:ℤ)^b*d

/-- For every sufficiently late hit, compare it to the hit one period later.
The two quotients have opposite parity. -/
theorem refine_hits {q : P} {b : ℕ} (hp : Projection) (h : PeriodAt q b) (hit : Hits q b) :
    Hits q (b+1) ∧ ∀ K : ℕ, ∃ j ≥ K, ∃ d : ℤ,
      E (orbit j q) = 1024 + (2:ℤ)^b*(2*d+1) := by
  obtain ⟨N,L,_,hs⟩ := eventual_difference hp h
  have pair (K : ℕ) : ∃ j ≥ K, ∃ d a : ℤ,
      E (orbit j q) = 1024 + (2:ℤ)^b*d ∧
      E (orbit (j+L) q) = 1024 + (2:ℤ)^b*(d+2*a+1) := by
    obtain ⟨j,hj,d,hd⟩ := hit (max K N)
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := hs j (le_trans (le_max_right _ _) hj)
    exact ⟨j,le_trans (le_max_left _ _) hj,d,a,hd,by rw [ha,hd]; ring⟩
  constructor <;> intro K <;> obtain ⟨j,hj,d,a,hd,ha⟩ := pair K
  · rcases Int.even_or_odd d with ⟨s,hs⟩ | ⟨s,hs⟩
    · exact ⟨j,hj,s,by rw [hd,hs,pow_succ]; ring⟩
    · exact ⟨j+L,by omega,s+a+1,by rw [ha,hs,pow_succ]; ring⟩
  · rcases Int.even_or_odd d with ⟨s,hs⟩ | ⟨s,hs⟩
    · exact ⟨j+L,by omega,s+a,by rw [ha,hs]; ring⟩
    · exact ⟨j,hj,s,by rw [hd,hs]⟩

theorem exact_levels {q w : P} (hp : Projection) (hw : Odd (E w))
    (hi : F q=q+(↑((2:ℤ)^22) : P)*w) (hq : Cong (2^22) (E q) 1024) (t K : ℕ) :
    ∃ j ≥ K, ∃ d : ℤ, E (orbit j q) = 1024+(2:ℤ)^(22+t)*(2*d+1) := by
  have start : PeriodAt q 22 := ⟨0,1,w,by decide,hi,hw⟩
  have hits (s : ℕ) : Hits q (22+s) := by
    induction s with
    | zero =>
      intro k
      obtain ⟨z,hz⟩ := initial_hits hi hq k
      exact ⟨k,le_rfl,z,by simpa using hz⟩
    | succ s ih => exact (refine_hits hp (period_all hp start s) ih).1
  exact (refine_hits hp (period_all hp start t) (hits t)).2 K

end
end OddPart
