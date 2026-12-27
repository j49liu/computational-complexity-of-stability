import Stability.Section11.PowerDirection

/-! Splitting off a regular direction in a real normed space. -/
noncomputable section
namespace Stability.PowerBound
open Filter Set Topology


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l : E →L[ℝ] ℝ} {v : E} {f : E → ℝ}
  {r : Rate} {x : ℕ → E}

def assemble (l : E →L[ℝ] ℝ) (v : E) (z : hyperplane l × ℝ) : E :=
  z.1.val + z.2 • v

@[simp] theorem assemble_axis (t : ℝ) : assemble l v (0,t) = t • v := by
  simp [assemble]

@[simp] theorem assemble_zero : assemble l v 0 = 0 := by
  simp [assemble]

theorem analytic_assemble : AnalyticAt ℝ (assemble l v) 0 := by
  have ha : AnalyticAt ℝ (fun z : hyperplane l × ℝ => z.1.val) 0 :=
    ((hyperplane l).subtypeL.analyticAt _).fun_comp analyticAt_fst
  exact ha.fun_add (analyticAt_snd.fun_smul analyticAt_const)

def split (hl : l v = 1) (x : E) : hyperplane l × ℝ :=
  (⟨x - l x • v,show l (x - l x • v) = 0 by rw [map_sub,map_smul,hl,smul_eq_mul,mul_one,sub_self]⟩,
    l x)

@[simp] theorem assemble_split (hl : l v = 1) (x : E) : assemble l v (split hl x) = x :=
  sub_add_cancel _ _

theorem split_limit (hl : l v = 1) (hx : Tendsto x along (𝓝 0)) :
    Tendsto (fun i => split hl (x i)) along (𝓝 0) := by
  have ht : Tendsto (fun i => l (x i)) along (𝓝 0) := by
    simpa [Function.comp_def] using (l.continuous.tendsto 0).comp hx
  have hy : Tendsto (fun i => (split hl (x i)).1) along (𝓝 0) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun i => x i - l (x i) • v) along (𝓝 0)
    simpa using hx.sub (ht.smul (tendsto_const_nhds (x := v)))
  exact hy.prodMk_nhds ht

theorem repair_at_line [FiniteDimensional ℝ E] (hl : l v = 1) (H : Repair (hyperplane l))
    (hf : AnalyticAt ℝ f 0) (hv : ¬ (fun t : ℝ => f (t • v)) =ᶠ[𝓝 0] 0)
    (hx : Tendsto x along (𝓝 0)) (he : Flat r (fun i => f (x i))) :
    ∃ y : ℕ → E, Flat r (fun i => y i - x i) ∧ ∀ᶠ i in along, f (y i) = 0 := by
  let := FiniteDimensional.complete ℝ E
  have ha : AnalyticAt ℝ (f ∘ assemble l v) 0 :=
    (show AnalyticAt ℝ f (assemble l v 0) by simpa using hf).comp analytic_assemble
  have hb : ¬ (fun t => f (assemble l v (0,t))) =ᶠ[𝓝 0] 0 := by simpa using hv
  have hz := split_limit hl hx
  obtain ⟨w,hw,hw'⟩ := repair_prepared H ha hb hz (r := r) (by simpa using he)
  exact ⟨fun i => assemble l v (w i),by simpa using hw.image hz (analytic_assemble (l := l) (v := v)),hw'⟩


end Stability.PowerBound
