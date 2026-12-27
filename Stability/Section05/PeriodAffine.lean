import Stability.Section05.PeriodPicard
import Stability.Section05.PeriodLoop

/-! # Existence and the area-preserving affine transport law

Three initial data determine the endpoint map. Applying the Wronskian
identity to two differences of solutions recovers the endpoint for
every other initial value. Composition covers finite subdivisions. -/
noncomputable section
namespace Stability.Period

structure Arrow where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  p : ℝ
  q : ℝ
  det : a*d - b*c = 1

namespace Arrow

def act (U : Arrow) (z : ℝ × ℝ) :=
  (U.p + U.a*z.1 + U.b*z.2,U.q + U.c*z.1 + U.d*z.2)

def undo (U : Arrow) (z : ℝ × ℝ) :=
  (U.d*(z.1-U.p) - U.b*(z.2-U.q),U.a*(z.2-U.q) - U.c*(z.1-U.p))

theorem left (U : Arrow) : Function.LeftInverse U.undo U.act := by
  intro z
  apply Prod.ext
  · simp only [act,undo]
    linear_combination z.1 * U.det
  · simp only [act,undo]
    linear_combination z.2 * U.det

theorem right (U : Arrow) : Function.RightInverse U.undo U.act := by
  intro z
  apply Prod.ext
  · simp only [act,undo]
    linear_combination (z.1-U.p) * U.det
  · simp only [act,undo]
    linear_combination (z.2-U.q) * U.det

theorem bijective (U : Arrow) : Function.Bijective U.act := ⟨U.left.injective,U.right.surjective⟩

def id : Arrow := ⟨1,0,0,1,0,0,by norm_num⟩

def comp (U V : Arrow) : Arrow :=
  ⟨U.a*V.a+U.b*V.c,U.a*V.b+U.b*V.d,U.c*V.a+U.d*V.c,U.c*V.b+U.d*V.d,
    (U.act (V.p,V.q)).1,(U.act (V.p,V.q)).2,by
      linear_combination (V.a*V.d-V.b*V.c) * U.det + V.det⟩

theorem comp_act (U V : Arrow) (z : ℝ × ℝ) : (U.comp V).act z = U.act (V.act z) := by
  apply Prod.ext <;> simp only [comp,act] <;> ring

end Arrow

namespace Law
open Set

structure Regular (T : ℝ → Law) : Prop where
  a : ContinuousOn (fun t => (T t).a) segment
  b : ContinuousOn (fun t => (T t).b) segment
  c : ContinuousOn (fun t => (T t).c) segment
  p : ContinuousOn (fun t => (T t).p) segment
  q : ContinuousOn (fun t => (T t).q) segment

variable {T : ℝ → Law}

theorem Regular.bound (h : Regular T) : Bounded T := by
  obtain ⟨a,A⟩ := isCompact_Icc.exists_bound_of_continuousOn h.a
  obtain ⟨b,B⟩ := isCompact_Icc.exists_bound_of_continuousOn h.b
  obtain ⟨c,C⟩ := isCompact_Icc.exists_bound_of_continuousOn h.c
  refine ⟨max 0 (max a (max b c)), le_max_left _ _, fun t ht => ?_⟩
  exact ⟨(A t ht).trans (by simp [le_max_iff]),(B t ht).trans (by simp [le_max_iff]),
    (C t ht).trans (by simp [le_max_iff])⟩

def vector (T : ℝ → Law) (t : ℝ) (z : ℝ × ℝ) :=
  ((T t).row₁ z.1 z.2,(T t).row₂ z.1 z.2)

theorem Regular.exists_solution (h : Regular T) (a b : ℝ) :
    ∃ x y, x 0 = a ∧ y 0 = b ∧ Solves T x y := by
  obtain ⟨K,hk,hb⟩ := h.bound
  have hr : Picard.Regular (vector T) (2*K) := by
    refine ⟨by positivity,?_,?_⟩
    · intro y hy
      exact (((h.a.domRestrict.mul hy.fst).add (h.b.domRestrict.mul hy.snd)).add h.p.domRestrict).prodMk
        (((h.c.domRestrict.mul hy.fst).sub (h.a.domRestrict.mul hy.snd)).add h.q.domRestrict)
    intro t ht x y
    obtain ⟨ha,hb,hc⟩ := hb t ht
    have h₁ : |x.1-y.1| ≤ ‖x-y‖ := norm_fst_le (x-y)
    have h₂ : |x.2-y.2| ≤ ‖x-y‖ := norm_snd_le (x-y)
    have he (r s : ℝ) (hr : |r| ≤ K) (hs : |s| ≤ ‖x-y‖) :
        |r*s| ≤ K*‖x-y‖ := by rw [abs_mul]; exact mul_le_mul hr hs (abs_nonneg _) hk
    rw [Prod.norm_def]
    apply max_le
    · change |(T t).row₁ x.1 x.2 - (T t).row₁ y.1 y.2| ≤ _
      rw [row₁,row₁,lin₁,lin₁,add_sub_add_right_eq_sub,add_sub_add_comm,← mul_sub,← mul_sub]
      exact (abs_add_le ..).trans (by linarith [he _ _ ha h₁,he _ _ hb h₂])
    · change |(T t).row₂ x.1 x.2 - (T t).row₂ y.1 y.2| ≤ _
      rw [row₂,row₂,lin₂,lin₂,add_sub_add_right_eq_sub,sub_sub_sub_comm,← mul_sub,← mul_sub]
      exact (abs_sub ..).trans (by linarith [he _ _ hc h₁,he _ _ ha h₂])
  obtain ⟨z,hz,hd⟩ := Picard.exists_solution hr (a,b)
  refine ⟨fun t => (z t).1,fun t => (z t).2,congrArg Prod.fst hz,congrArg Prod.snd hz,?_⟩
  intro t ht
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t ht),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t ht)⟩

def Carries (T : ℝ → Law) (u v : ℝ × ℝ) : Prop :=
  ∃ x y : ℝ → ℝ, (x 0,y 0) = u ∧ (x 1,y 1) = v ∧ Solves T x y

theorem Regular.affine (h : Regular T) :
    ∃ U : Arrow, ∀ u v, Carries T u v ↔ v = U.act u := by
  obtain ⟨p,q,hp,hq,ho⟩ := h.exists_solution 0 0
  obtain ⟨a,c,ha,hc,hl⟩ := h.exists_solution 1 0
  obtain ⟨b,d,hb,hd,hr⟩ := h.exists_solution 0 1
  have hw := (hl.difference ho).wronskian (hr.difference ho)
  simp only [ha,hb,hc,hd,hp,hq,sub_zero,one_mul,zero_mul] at hw
  let U : Arrow := ⟨a 1-p 1,b 1-p 1,c 1-q 1,d 1-q 1,p 1,q 1,by linarith⟩
  have endpoint {x y : ℝ → ℝ} (hx : Solves T x y) : (x 1,y 1) = U.act (x 0,y 0) := by
    have h₁ := (hx.difference ho).wronskian (hr.difference ho)
    have h₂ := (hl.difference ho).wronskian (hx.difference ho)
    simp only [ha,hb,hc,hd,hp,hq,sub_zero,mul_one,mul_zero,one_mul,zero_mul] at h₁ h₂
    apply Prod.ext <;> simp only [Arrow.act,U]
    · linear_combination -(a 1-p 1)*h₁ - (b 1-p 1)*h₂ + (x 1-p 1)*hw
    · linear_combination -(c 1-q 1)*h₁ - (d 1-q 1)*h₂ + (y 1-q 1)*hw
  refine ⟨U,fun u v => ⟨?_,?_⟩⟩
  · rintro ⟨x,y,rfl,rfl,hx⟩
    exact endpoint hx
  rintro rfl
  obtain ⟨x,y,hx,hy,hs⟩ := h.exists_solution u.1 u.2
  exact ⟨x,y,Prod.ext hx hy,by rw [endpoint hs,hx,hy],hs⟩

def Piecewise : List (ℝ → Law) → ℝ × ℝ → ℝ × ℝ → Prop
  | [], u, v => v = u
  | T :: L, u, v => ∃ w, Carries T u w ∧ Piecewise L w v

theorem piecewise_affine {L : List (ℝ → Law)} (h : ∀ T ∈ L, Regular T) :
    ∃ U : Arrow, Function.Bijective U.act ∧ ∀ u v, Piecewise L u v ↔ v = U.act u := by
  induction L with
  | nil => exact ⟨Arrow.id,Arrow.id.bijective,fun u v => by simp [Piecewise,Arrow.act,Arrow.id]⟩
  | cons T L ih =>
    obtain ⟨U,hu⟩ := (h _ (List.mem_cons_self ..)).affine
    obtain ⟨V,_,hv⟩ := ih (fun S hs => h S (List.mem_cons_of_mem _ hs))
    exact ⟨V.comp U,(V.comp U).bijective,fun u v => by simp [Piecewise,hu,hv,Arrow.comp_act]⟩

end Law

theorem real_loop_exists : ∃ x y w z, RealLoop x y w z := by
  have h : Law.Regular baseLaw := by
    constructor <;> apply Continuous.continuousOn <;> simp only [baseLaw]
    · fun_prop (disch := intro t; exact mul_ne_zero (by norm_num) (denominator t).ne')
    · fun_prop (disch := intro t; exact (denominator t).ne')
    · fun_prop (disch := intro t; exact (denominator t).ne')
    · exact continuous_const
    · exact continuous_const
  have hl (x y : ℝ → ℝ) (hf : Law.Solves baseLaw x y) : Law.LinearSolution baseLaw x y := by
    intro t ht
    simpa only [Law.row₁,Law.row₂,show (baseLaw t).p = 0 from rfl,
      show (baseLaw t).q = 0 from rfl,add_zero] using hf t ht
  obtain ⟨x,y,hx,hy,h₁⟩ := h.exists_solution 1 0
  obtain ⟨w,z,hw,hz,h₂⟩ := h.exists_solution 0 1
  exact ⟨x,y,w,z,hl _ _ h₁,hl _ _ h₂,hx,hy,hw,hz⟩

end Stability.Period
