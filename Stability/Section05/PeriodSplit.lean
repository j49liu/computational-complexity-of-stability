import Stability.Section05.PeriodExact

/-! # Subdividing a piece at any parameter value

The chain rule identifies the restrictions of a solution with
solutions on the rescaled pieces. Uniqueness of the endpoint map
then gives both directions of the equivalence. -/
noncomputable section
namespace Stability.Period.Pull.Param
open Set Extension

theorem rescale (p : Param ℝ) (v t x y : ℝ) :
    (p.law v t).row₁ x y = (p.law 1 t).row₁ x y * v ∧
    (p.law v t).row₂ x y = (p.law 1 t).row₂ x y * v := by
  have hd (f : ℝ → ℝ) : D v f t = D 1 f t * v := fderiv_eq_deriv_mul
  have hh : Pull.h p.u p.V v t = Pull.h p.u p.V 1 t * v := by
    unfold Pull.h H
    rw [hd,hd]
    ring
  have hb : b p.u p.V v t = b p.u p.V 1 t * v := by
    unfold b beta
    rw [hd,hd]
    ring
  have hp (c : ℝ) (R Y : ℝ → ℝ) : P c p.u p.V R Y v t =
      P c p.u p.V R Y 1 t * v := by
    unfold P first
    unfold Pull.h at hh
    rw [hh,hd,hd]
    ring
  have hq (c : ℝ) (R Y : ℝ → ℝ) : Q c p.u p.V R Y v t =
      Q c p.u p.V R Y 1 t * v := by
    have he (d) : Q c p.u p.V R Y d t =
        B c p.u R t * P c p.u p.V R Y d t + R t * p.u t^2 * Y t * b p.u p.V d t := rfl
    rw [he,he,hp,hb]
    ring
  simp only [Law.row₁,Law.row₂,Law.lin₁,Law.lin₂,law,m,a,hh,hb,hp,hq]
  constructor <;> ring

variable {p : Param ℝ} {f g τ : ℝ → ℝ}

theorem reparam (hp : p.path) (h : Law.Solves (p.law 1) f g)
    (hd : ∀ t ∈ Picard.I, DifferentiableAt ℝ τ t) (ht : MapsTo τ Picard.I Picard.I) :
    Law.Carries ((p.comp τ).law 1) (f (τ 0),g (τ 0)) (f (τ 1),g (τ 1)) := by
  refine ⟨f ∘ τ,g ∘ τ,rfl,rfl,?_⟩
  intro t hs
  have he := (hd t hs).hasDerivAt
  obtain ⟨ha,hb⟩ := h _ (ht hs)
  rw [law_comp (hp _ (ht hs)) he,(p.rescale _ _ _ _).1,(p.rescale _ _ _ _).2]
  exact ⟨ha.comp t he,hb.comp t he⟩

theorem line_mem {x y : ℝ} (hx : x ∈ Picard.I) (hy : y ∈ Picard.I) :
    MapsTo (line x y) Picard.I Picard.I := by
  intro t ht
  exact convex_Icc (𝕜 := ℝ) (0:ℝ) 1 hx hy (sub_nonneg.mpr ht.2) ht.1
    (sub_add_cancel 1 t)

theorem subpath (hp : p.path) {x y : ℝ} (hx : x ∈ Picard.I) (hy : y ∈ Picard.I) :
    (p.comp (line x y)).path := by
  intro t ht
  exact (hp _ (line_mem hx hy ht)).comp
    ((line_smooth x y t).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2))

theorem split (hp : p.path) {s : ℝ} (hs : s ∈ Picard.I) (u v : ℝ × ℝ) :
    travel [p] u v ↔ travel [p.comp (line 0 s),p.comp (line s 1)] u v := by
  have h₀ : (0:ℝ) ∈ Picard.I := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Picard.I := right_mem_Icc.mpr zero_le_one
  obtain ⟨f,g,hf,hg,hd⟩ := (regular hp).exists_solution u.1 u.2
  have hleft := reparam hp hd
    (fun t _ => (line_smooth 0 s t).differentiableAt (by norm_num)) (line_mem h₀ hs)
  have hright := reparam hp hd
    (fun t _ => (line_smooth s 1 t).differentiableAt (by norm_num)) (line_mem hs h₁)
  simp only [show line 0 s 0 = 0 by simp [line],show line 0 s 1 = s by simp [line],
    hf,hg,Prod.mk.eta] at hleft
  simp only [show line s 1 0 = s by simp [line],show line s 1 1 = 1 by simp [line]] at hright
  have ha : travel [p] u (f 1,g 1) := ⟨_,⟨f,g,Prod.ext hf hg,rfl,hd⟩,rfl⟩
  have hb : travel [p.comp (line 0 s),p.comp (line s 1)] u (f 1,g 1) :=
    ⟨_,hleft,_,hright,rfl⟩
  obtain ⟨_,_,hA⟩ := period_flat (L := [p]) (by simpa using hp)
  obtain ⟨_,_,hB⟩ := period_flat (L := [p.comp (line 0 s),p.comp (line s 1)])
    (by simpa using And.intro (subpath hp h₀ hs) (subpath hp hs h₁))
  rw [hA _ (.refl _),hB _ (.refl _),← (hA _ (.refl _) _ _).mp ha,← (hB _ (.refl _) _ _).mp hb]

end Stability.Period.Pull.Param

namespace Stability.Period.Pull.Param

/-- Homotopies on successive rectangular subdivisions. Different
strips can use different subdivisions of the time interval. -/
inductive Homotopic : List (Param ℝ) → List (Param ℝ) → Prop where
  | grid {L K : List (Param ℝ)} : Deform L K → Homotopic L K
  | divide {p : Param ℝ} {s : ℝ} : p.path → s ∈ Picard.I →
      Homotopic [p] [p.comp (line 0 s),p.comp (line s 1)]
  | symm {L K : List (Param ℝ)} : Homotopic L K → Homotopic K L
  | trans {L K M : List (Param ℝ)} : Homotopic L K → Homotopic K M → Homotopic L M
  | append {L K M N : List (Param ℝ)} : Homotopic L K → Homotopic M N →
      Homotopic (L ++ M) (K ++ N)

variable {L K : List (Param ℝ)}

theorem Homotopic.invariant (h : Homotopic L K) (u v : ℝ × ℝ) :
    travel L u v ↔ travel K u v := by
  induction h generalizing u v with
  | grid h => exact h.invariant u v
  | divide hp hs => exact split hp hs u v
  | symm _ ih => exact (ih u v).symm
  | trans _ _ ih ik => exact (ih u v).trans (ik u v)
  | append _ _ ih ik =>
    rw [travel_append,travel_append]
    exact exists_congr fun w => and_congr (ih u w) (ik w v)

/-- Lemma 5.1 for finite C¹ path lists, C² homotopy strips and
arbitrary finite time subdivisions. -/
theorem flat_transport (h : ∀ p ∈ L, p.path) :
    ∃ U : Arrow, U.a * U.d - U.b * U.c = 1 ∧ Function.Bijective U.act ∧
      ∀ K, Homotopic L K → ∀ u v, travel K u v ↔ v = U.act u := by
  obtain ⟨U,hU,hf⟩ := piecewise_affine L h
  exact ⟨U,U.det,hU,fun _ hK u v => (hK.invariant u v).symm.trans (hf u v)⟩

end Stability.Period.Pull.Param

namespace Stability.Period.Pull

theorem System.homotopic {x y : ℝ} (s : System x y) (L : List Loop)
    {K : List (Param ℝ)} (h : Param.Homotopic (L.map s.paths) K) (u v : ℝ × ℝ) :
    Param.travel K u v ↔ v = s.actions.run L u :=
  (h.invariant u v).symm.trans (s.run L u v)

end Stability.Period.Pull
