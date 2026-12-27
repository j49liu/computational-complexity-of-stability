import Stability.Section11.AverageEffective
import Plane.GerkoGermFlow

/-! A common short time for the analytic germ and forward solutions.
Uniqueness is used only on compact subintervals. -/
noncomputable section
namespace Stability.Average.Flow
open Plane Set Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : E → E} {x : E} {γ : ℝ → E}

structure Germ (F : E → E) (x : E) where
  U : Set E
  near : U ∈ 𝓝 x
  δ : ℝ
  pos : 0 < δ
  path : E × ℝ → E
  start : ∀ y ∈ U, path (y,0) = y
  analytic : ∀ y ∈ U, ∀ t ∈ Ioo (-δ) δ, AnalyticAt ℝ path (y,t)
  solve : ∀ y ∈ U, ∀ t ∈ Ioo (-δ) δ,
    HasDerivAt (fun s => path (y,s)) (F (path (y,t))) t

theorem germ (h : AnalyticAt ℝ F x) : Nonempty (Germ F x) := by
  let G := fun z : ℝ × E => F z.2
  have ha : AnalyticAt ℝ G (0,x) := h.comp analyticAt_snd
  obtain ⟨g,U,hU,d,hd,hg⟩ := Dulac.GermFlow.analytic_local ha
  let i (p : E × ℝ) := (((0:ℝ),p.1),p.2)
  have hi (p : E × ℝ) : AnalyticAt ℝ i p :=
    (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
  refine ⟨(fun y => ((0:ℝ),y)) ⁻¹' U,?_,d,hd,g ∘ i,?_,?_,?_⟩
  · exact (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hU
  · exact fun y hy => (hg (0,y) hy).1
  · exact fun y hy t ht => ((hg (0,y) hy).2 t ht).1.comp_of_eq (hi (y,t)) rfl
  exact fun y hy t ht => ((hg (0,y) hy).2 t ht).2

namespace Germ
omit [CompleteSpace E]
variable (a : Germ F x)

theorem initial : x ∈ a.U := mem_of_mem_nhds a.near

theorem at_zero : (0:ℝ) ∈ Ioo (-a.δ) a.δ := ⟨neg_neg_of_pos a.pos,a.pos⟩

theorem in_time {t : ℝ} (ht : 0 ≤ t) (hd : t < a.δ) :
    t ∈ Ioo (-a.δ) a.δ := ⟨a.at_zero.1.trans_le ht,hd⟩

theorem matches_solution (hl : LocallyLipschitz F) {y : E} (hy : y ∈ a.U)
    (hγ : ODE.Solves F y γ) {t : ℝ} (ht : 0 ≤ t) (hd : t < a.δ) :
    a.path (y,t) = γ t := by
  let v (s : ℝ) := a.path (y,s)
  have hv (s) (hs : s ∈ Icc 0 t) : HasDerivAt v (F (v s)) s :=
    a.solve y hy s (a.in_time hs.1 (hs.2.trans_lt hd))
  have hvc : ContinuousOn v (Icc 0 t) :=
    fun s hs => (hv s hs).continuousAt.continuousWithinAt
  have hc : ContinuousOn γ (Icc 0 t) := hγ.2.continuousOn.mono Icc_subset_Ici_self
  have hs := (isCompact_Icc.image_of_continuousOn hvc).union
    (isCompact_Icc.image_of_continuousOn hc)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hl.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F)
    (s := fun _ => v '' Icc 0 t ∪ γ '' Icc 0 t) (K := K) (fun _ _ => hK)
    hvc (fun s h => (hv s (Ico_subset_Icc_self h)).hasDerivWithinAt)
    (fun s h => .inl ⟨s,Ico_subset_Icc_self h,rfl⟩)
    hc (fun s h => (hγ.2 s h.1).mono (Ici_subset_Ici.mpr h.1))
    (fun s h => .inr ⟨s,Ico_subset_Icc_self h,rfl⟩)
    ((a.start y hy).trans hγ.1.symm) (right_mem_Icc.mpr ht)

end Germ

end Stability.Average.Flow
