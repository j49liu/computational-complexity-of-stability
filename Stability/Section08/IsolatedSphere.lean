import Stability.Section08.IsolatedTravel

/-! # A nowhere vanishing sphere field with the prescribed integral test

The zero amplitude sector simply rotates. In every other sector the
matching speed factors give the original integral bound without a
constant depending on the amplitude. A single fixed sector realizes
the unbounded witnesses. -/

noncomputable section
namespace Stability.Uniform.Tensor.Spin
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {n k : ℕ} {J : Type} [Fintype J]

def idle (x y : V (Fin n)) (T t : ℝ) :=
  put 0 0 (cos (t-T) • x - sin (t-T) • y) (sin (t-T) • x + cos (t-T) • y)

theorem split_allow_zero (hn : 0 < n) (z : V (Fin n)) :
    ∃ u : ℝ, ∃ v, sq v = 1 ∧ z = u • v := by
  by_cases h : z = 0
  · refine ⟨0,Pi.single (⟨0,hn⟩ : Fin n) 1,?_,by simp [h]⟩
    simp [sq,Pi.single_apply]
  obtain ⟨u,_,v,hv,he⟩ := sq_split h
  exact ⟨u,v,hv,he⟩

namespace Data
variable {S : Sphere n J} (D : Data S k) {e : ℕ}

theorem idle_travels (e : ℕ) (x y : V (Fin n)) (T : ℝ) (hs : sq x + sq y = 1) :
    Travels (D.T e) (idle x y T) := by
  intro t
  have h := (Real.hasDerivAt_cos (t-T)).comp_sub_const t T
  have g := (Real.hasDerivAt_sin (t-T)).comp_sub_const t T
  constructor
  · rw [idle,put_sq,rigid,Real.cos_sq_add_sin_sq,hs]
    norm_num
  apply (put_deriv (hasDerivAt_const t (0:ℝ)) (hasDerivAt_const t (0:ℝ))
    ((h.smul_const x).sub (g.smul_const y)) ((g.smul_const x).add (h.smul_const y))).congr_deriv
  simp only [Data.T,idle,putA,putB,putX,putY,neg_smul,zero_smul,neg_zero]
  congr 1 <;> abel

/-- A property of the old integral that holds for a trajectory ending
at every prescribed point passes to the rotating extension. -/
theorem ending (hn : 0 < n) (P : ℝ → Prop) (hp : P 0)
    (h : ∀ z, sq z = 1 → ∀ l r : ℝ, l ≤ r → ∃ q : ℝ → V (Fin n),
      q r = z ∧ Travels (S.T e) q ∧ P (∫ t in l..r, S.R (q t)))
    (z : Point n) (hz : sq z = 1) (l r : ℝ) (hl : l ≤ r) :
    ∃ p, p r = z ∧ Travels (D.T e) p ∧ P (∫ t in l..r, D.R (p t)) := by
  obtain ⟨a,b,x,y,rfl⟩ : ∃ a b x y, z = put a b x y :=
    ⟨_,_,_,_,(rebuild z).symm⟩
  by_cases ha : a^2+b^2 = 0
  · have ha₀ : a = 0 := by nlinarith [sq_nonneg b]
    have hb₀ : b = 0 := by nlinarith [sq_nonneg a]
    subst a b
    rw [put_sq,ha,zero_add] at hz
    refine ⟨idle x y r,by simp [idle],D.idle_travels _ _ _ _ hz,?_⟩
    simpa [D.reward,idle] using hp
  obtain ⟨v,w,he⟩ := unpack (lt_of_le_of_ne (by positivity) (Ne.symm ha)) x y
  obtain ⟨u,v,hv,rfl⟩ := split_allow_zero hn v
  rw [he,pack_sq,sq_scale,hv,mul_one] at hz
  let c := freq k a b u
  obtain ⟨q,hend,hq,hq'⟩ := h v hv (c*l) (c*r)
    (mul_le_mul_of_nonneg_left hl (freq_nonneg _ _ _ _))
  refine ⟨ride k a b r u w q,?_,D.travels _ _ _ _ _ hq hz,?_⟩
  · rw [ride_end,he,show q (freq k a b u*r) = v from hend]
  rw [D.integrated _ _ _ _ _ hq]
  exact hq'

theorem through (hn : 0 < n) (e : ℕ) (z : Point n) (hz : sq z = 1) :
    ∃ p, Travels (D.T e) p ∧ p 0 = z := by
  have h (x : V (Fin n)) (hx : sq x = 1) (a b : ℝ) (_ : a ≤ b) :
      ∃ q, q b = x ∧ Travels (S.T e) q ∧ (fun _ : ℝ => True) (∫ t in a..b, S.R (q t)) := by
    obtain ⟨q,hq,h₀⟩ := S.through e x hx
    exact ⟨fun t => q (t-b),by simpa using h₀,
      fun t => ⟨(hq _).1,(hq (t-b)).2.comp_sub_const t b⟩,trivial⟩
  obtain ⟨p,hp,hp',_⟩ := D.ending hn (fun _ => True) trivial h z hz 0 0 le_rfl
  exact ⟨p,hp',hp⟩

theorem infinite (he : ¬Plane.Index.FiniteSection e) (L : ℝ) :
    ∃ p, Travels (D.T e) p ∧ ∃ T, 0 ≤ T ∧ L < ∫ t in (0:ℝ)..T, D.R (p t) := by
  obtain ⟨q,hq,t,ht,hl⟩ := S.infinite e he L
  let c := freq k half 0 1
  have hc : 0 < c := by
    have hp := half_pos
    unfold c freq
    positivity
  have h1 : half^2+(0:ℝ)^2 + (half^2+0^2) * (1^2 + sq (0 : V (Fin n))) = 1 := by
    norm_num [half_sq,sq]
  refine ⟨_, D.travels half 0 0 1 0 hq h1,t / c,div_nonneg ht hc.le,?_⟩
  rw [D.integrated _ _ _ _ _ hq,mul_zero,show freq k half 0 1 * (t/c) = t from
    mul_div_cancel₀ t hc.ne']
  exact hl

def sphere (hn : 0 < n) : Sphere (N n) (J ⊕ J) where
  T := D.T
  R := D.R
  factors _ := D.factors
  tform := D.tform
  todd := D.odd
  fform := D.fform
  fodd _ := D.fodd
  squares _ _ := rfl
  through := D.through hn
  finite e he := by
    obtain ⟨M,hM,h⟩ := S.finite e he
    exact ⟨M,hM,D.ending hn (fun z => z ≤ M) hM h⟩
  infinite _ := D.infinite

end Data
end Stability.Uniform.Tensor.Spin
