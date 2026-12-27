import Mathlib

/-! # Recovering the two curves in Sections 5 and 6

The equations avoid division by a coordinate at a cut. The algebraic
cancellations apply in the local ring of regular rational expressions. -/
noncomputable section
namespace Stability.Period

def curve (u v y k : ℝ) : Prop := y^2 = 1 - 4*k*v - 4*k^2*u^4

variable {u v y z k r q : ℝ}

theorem root_equation (h : curve u v y k) :
    (1+y)*(1-y) = 4*k*(v+k*u^4) := by
  unfold curve at h
  linear_combination -h

theorem negative_branch (h : curve u v y k) (hk : k ≠ 0) (hy : 1-y ≠ 0) :
    (1+y)/(2*k) = 2*(v+k*u^4)/(1-y) := by
  rw [div_eq_div_iff (by positivity) hy]
  linear_combination root_equation h

theorem forcing_identity (h : curve u v y k) (hk : k ≠ 0)
    (hz : z = (1+y)/(2*k)) : z-v = k*(z^2+u^4) := by
  have ht : y = 2*k*z - 1 := by
    have h' := (eq_div_iff (by positivity : 2*k ≠ 0)).mp hz
    linarith
  rw [ht] at h
  unfold curve at h
  apply mul_left_cancel₀ (show 4*k ≠ 0 by positivity)
  linear_combination -h

theorem forcing_positive (h : curve u v y k) (hk : 0 < k)
    (hΔ : 0 < v^2 + u^4) (hz : z = (1+y)/(2*k)) :
    0 < z^2 + u^4 ∧ 0 < z-v := by
  have hf := forcing_identity h hk.ne' hz
  have he : 0 < z^2 + u^4 := by
    by_contra! he
    have hu : u^4 = 0 := by linarith [sq_nonneg z, show 0 ≤ u^4 by positivity]
    have hzs : z^2 = 0 := by linarith [sq_nonneg z]
    have hz' : z = 0 := sq_eq_zero_iff.mp hzs
    rw [hzs,hu,hz'] at hf
    have hv : v = 0 := by linarith
    rw [hv,hu] at hΔ
    norm_num at hΔ
  exact ⟨he,hf.symm ▸ mul_pos hk he⟩

def splitLeft (r q y z : ℝ) := 2*r^2*z+q^2*y
def splitRight (r q y z : ℝ) := 2*r^2*z-q^2*y
def splitProduct (r q u : ℝ) := (4*r^4-q^4)*(1+r^4*q^4*u^4)

/-- The split product, also valid at either coordinate cut. -/
theorem split_identity (hy : curve u v y (r^4)) (hz : curve u v z (q^4 / 4)) :
    splitLeft r q y z * splitRight r q y z = splitProduct r q u := by
  unfold curve at hy hz
  unfold splitLeft splitRight splitProduct
  linear_combination 4*r^4*hz - q^4*hy

theorem split_vanishes (r q u : ℝ) :
    splitProduct r q u = 0 ↔ q^2 = 2*r^2 := by
  have hp : 0 < 1 + r^4*q^4*u^4 := by positivity
  unfold splitProduct
  rw [mul_eq_zero,or_iff_left hp.ne']
  constructor
  · intro h
    have ht : (q^2)^2 = (2*r^2)^2 := by linarith
    exact (sq_eq_sq₀ (sq_nonneg _) (by positivity)).mp ht
  · intro h
    linear_combination -(q^2+2*r^2)*h

theorem split_recover_yz (r q L D : ℝ) (hr : r ≠ 0) (hq : q ≠ 0) :
    let y := (L-D)/(2*q^2)
    let z := (L+D)/(4*r^2)
    splitLeft r q y z = L ∧ splitRight r q y z = D := by
  simp only [splitLeft,splitRight]
  constructor <;> field_simp <;> ring

def recoverV (r q u y z : ℝ) :=
  (2-y^2-z^2-(4*r^8+q^8/4)*u^4)/(4*r^4+q^4)

theorem recoverV_of_curves (hy : curve u v y (r^4)) (hz : curve u v z (q^4/4))
    (h : 0 < 4*r^4+q^4) :
    recoverV r q u y z = v := by
  unfold curve at hy hz
  unfold recoverV
  rw [div_eq_iff h.ne']
  linear_combination -hy - hz

/-- Converse, including the two coordinate cuts. -/
theorem curves_of_split (h : 0 < 4*r^4+q^4)
    (hp : splitLeft r q y z * splitRight r q y z = splitProduct r q u) :
    curve u (recoverV r q u y z) y (r^4) ∧
    curve u (recoverV r q u y z) z (q^4 / 4) := by
  set t := recoverV r q u y z
  have hv : t*(4*r^4+q^4) = 2-y^2-z^2-(4*r^8+q^8/4)*u^4 :=
    (eq_div_iff h.ne').mp rfl
  unfold splitLeft splitRight splitProduct at hp
  unfold curve
  constructor
  · apply mul_left_cancel₀ h.ne'
    linear_combination 4*r^4*hv - hp
  · apply mul_left_cancel₀ h.ne'
    linear_combination q^4*hv + hp

theorem recover_pair (r q u L D : ℝ) (hr : r ≠ 0) (hq : q ≠ 0)
    (hp : L*D = splitProduct r q u) :
    let y := (L-D)/(2*q^2)
    let z := (L+D)/(4*r^2)
    let v := recoverV r q u y z
    curve u v y (r^4) ∧ curve u v z (q^4/4) := by
  dsimp only
  obtain ⟨hL,hD⟩ := split_recover_yz r q L D hr hq
  apply curves_of_split (by positivity)
  rwa [hL,hD]

/-- Regular gluing by squared denominators allows some denominators
to vanish at the point under consideration. -/
theorem glue {ι : Type} [Fintype ι] (N D : ι → ℝ) (x : ℝ)
    (hex : ∃ i, D i ≠ 0) (h : ∀ i, D i ≠ 0 → N i / D i = x) :
    (∑ i, D i * N i)/(∑ i, D i ^ 2) = x := by
  obtain ⟨j,hj⟩ := hex
  have hp : 0 < ∑ i, D i ^ 2 := Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hj⟩
  rw [div_eq_iff hp.ne',Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : D i = 0
  · simp [hi]
  rw [(div_eq_iff hi).mp (h i hi)]
  ring


section LocalRing
variable {R : Type*} [CommRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def numerator (f : ι → R) (i : ι) :=
  ∏ j ∈ Finset.univ.erase i, f j ^ 2

/-- At cut j each other weight is divisible by the *square* of the
cut equation in any ring in which the common denominator is a unit. -/
theorem weight_other (f W : ι → R)
    (hden : IsUnit (∑ i, numerator f i))
    (hw : ∀ i, W i * (∑ k, numerator f k) = numerator f i)
    {i j : ι} (hij : i ≠ j) : f j ^ 2 ∣ W i := by
  rw [← hden.dvd_mul_right,hw]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩)

/-- Interpolate prescribed values T to second order along each cut.
Here V i stands for the regular expression T i * S / (S² + f i²). -/
theorem weight_interpolation (f W T V : ι → R) (S : R)
    (hden : IsUnit (∑ i, numerator f i))
    (hw : ∀ i, W i * (∑ k, numerator f k) = numerator f i)
    (hunit : ∀ i, IsUnit (S^2 + f i^2))
    (hv : ∀ i, V i * (S^2 + f i^2) = T i * S) (j : ι) :
    f j ^ 2 ∣ S * (∑ i, W i * V i) - T j := by
  have hs : ∑ i, W i = 1 := by
    apply hden.mul_left_inj.mp
    rw [Finset.sum_mul, one_mul]
    exact Finset.sum_congr rfl (fun i _ => hw i)
  suffices f j ^ 2 ∣ ∑ i, W i * (S * V i - T j) by
    simp_rw [mul_sub, mul_left_comm (W _) S (V _)] at this
    rwa [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hs, one_mul] at this
  apply Finset.dvd_sum
  intro i _
  by_cases h : i = j
  · subst i
    apply dvd_mul_of_dvd_right
    rw [← (hunit j).dvd_mul_right]
    refine ⟨-T j, ?_⟩
    linear_combination S * hv j
  exact dvd_mul_of_dvd_left (weight_other f W hden hw h) _

/-- If the prescribed ratio is ±h and f=h²-2, then f cancels from LD. -/
theorem ratio_cancel {f h r q u : R} (hf : h^2-2=f) (hq : f ∣ q-h*r) :
    f ∣ (4*r^4-q^4)*(1+r^4*q^4*u^4) := by
  have ht : f ∣ h^2-2 := hf.symm ▸ dvd_refl f
  have hr : f ∣ q^2-2*r^2 := by
    rw [show q^2-2*r^2 = (q-h*r)*(q+h*r)+(h^2-2)*r^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left hq _) (dvd_mul_of_dvd_left ht _)
  rw [show 4*r^4-q^4 = (q^2-2*r^2)*(-(q^2+2*r^2)) by ring]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr _) _

/-- At a first-coordinate cut, L is a unit, r vanishes, and the
prescribed value of L is ±q². -/
theorem first_cut_cancel {f L D r q u T : R} (hl : IsUnit L) (hr : f ∣ r)
    (ht : T^2 = q^4) (hv : f^2 ∣ L-T)
    (hp : L*D = (4*r^4-q^4)*(1+r^4*q^4*u^4)) : f^2 ∣ L+D := by
  rw [← hl.dvd_mul_left]
  have hr' : f^2 ∣ r^2 := pow_dvd_pow_of_dvd hr 2
  rw [show L*(L+D) = (L-T)*(L+T) + r^2*(4*r^2+(4*r^4-q^4)*r^2*q^4*u^4) by
    linear_combination hp + ht]
  exact dvd_add (dvd_mul_of_dvd_left hv _) (dvd_mul_of_dvd_left hr' _)

/-- At a second-coordinate cut the other numerator L-D cancels. -/
theorem second_cut_cancel {f L D r q u T : R} (hl : IsUnit L) (hq : f ∣ q)
    (ht : T^2 = 4*r^4) (hv : f^2 ∣ L-T)
    (hp : L*D = (4*r^4-q^4)*(1+r^4*q^4*u^4)) : f^2 ∣ L-D := by
  rw [← hl.dvd_mul_left]
  have hq' : f^2 ∣ q^2 := pow_dvd_pow_of_dvd hq 2
  rw [show L*(L-D) = (L-T)*(L+T) + q^2*(q^2-(4*r^4-q^4)*q^2*r^4*u^4) by
    linear_combination -hp + ht]
  exact dvd_add (dvd_mul_of_dvd_left hv _) (dvd_mul_of_dvd_left hq' _)

end LocalRing
end Stability.Period
