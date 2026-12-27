import Stability.AppendixB.FiveProgramDimensions
import Stability.AppendixC.ReturnRadius
import Stability.AppendixC.ReturnUpper
import Stability.Section01.Growth

/-! # Padding the fields of Theorem C.1 and Corollary C.5

A returning orbit has zero component in every extra contracting
coordinate. Projection therefore preserves its nonconstancy. The
bounds on all trajectories use the Euclidean squared-radius identity
before each new coordinate is added. -/
noncomputable section
namespace Stability.Slit
open Plane Pad Power
open scoped ContDiff

section Free
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : E → E} {H : G → G} {L : E ≃L[ℝ] G}

/-- Period exclusion is preserved by a continuous linear conjugacy,
including for fields with nonunique trajectories. -/
theorem free_pull (hc : ∀ x, L (F x) = H (L x)) (h : Period.Free H) :
    Period.Free F := by
  obtain ⟨r,hr,hno⟩ := h
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (L.continuous.continuousAt (x := 0)) r hr
  refine ⟨δ,hδ,?_⟩
  rintro ⟨γ,d,hγ,hd',⟨u,hu,hne⟩,hh⟩
  refine hno ⟨L ∘ γ,d,PowerPadding.change_coordinates hc hγ,hd',
    ⟨u,hu,fun he => hne (L.injective he)⟩,fun t ht => ?_⟩
  obtain ⟨he,hb⟩ := hh t ht
  refine ⟨congrArg L he,?_⟩
  simpa only [Function.comp_apply,map_zero,dist_zero_right] using
    hd (show dist (γ t) 0 < δ by simpa using hb)

theorem free_conjugate (hc : ∀ x, L (F x) = H (L x)) : Period.Free F ↔ Period.Free H := by
  refine ⟨free_pull (L := L.symm) ?_,free_pull hc⟩
  intro y
  apply L.injective
  rw [hc,L.apply_symm_apply,L.apply_symm_apply]

theorem free_product (n : ℕ) (F : E → E) :
    Period.Free (Pad.field n F) ↔ Period.Free F := by
  constructor
  · rintro ⟨r,hr,hno⟩
    refine ⟨r,hr,?_⟩
    rintro ⟨γ,d,hγ,hd,⟨u,hu,hne⟩,hh⟩
    have hl : ODE.Solves (Pad.field n F) (γ 0,0) (fun t => (γ t,0)) := by
      simpa [decay] using Pad.lift hγ (0 : Extra n)
    refine hno ⟨fun t => (γ t,(0 : Extra n)),d,hl,hd,⟨u,hu,fun he => hne (congrArg Prod.fst he)⟩,fun t ht => ?_⟩
    exact ⟨Prod.ext (hh t ht).1 rfl,by simpa [Prod.norm_def,hr] using (hh t ht).2⟩
  rintro ⟨r,hr,hno⟩
  refine ⟨r,hr,?_⟩
  rintro ⟨γ,d,hγ,hd,⟨u,hu,hne⟩,hh⟩
  obtain ⟨ha,hb⟩ := Pad.project hγ
  have he : γ d = γ 0 := by simpa only [zero_add] using (hh 0 le_rfl).1
  have hz : (γ 0).2 = 0 := by
    by_contra hn
    have ht : ‖decay (γ 0).2 d‖ < ‖(γ 0).2‖ := by
      rw [decay,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) (Real.exp_lt_one_iff.mpr (by linarith))
    rw [← hb _ hd.le,he] at ht
    exact lt_irrefl _ ht
  refine hno ⟨Prod.fst ∘ γ,d,ha,hd,⟨u,hu,fun he' => hne (Prod.ext he' ?_)⟩,
    fun t ht => ⟨congrArg Prod.fst (hh t ht).1,(norm_fst_le _).trans_lt (hh t ht).2⟩⟩
  rw [hb _ hu.1.le,hz,decay,smul_zero]

end Free

variable {n k : ℕ} {F G : Space n → Space n} {K : ℝ}

/-- Add m contracting coordinates with the original first two coordinates
kept in place. -/
def extend (F : Space n → Space n) : (m : ℕ) → Space (n+m) → Space (n+m)
  | 0 => F
  | m+1 => FivePad.field (extend F m)

theorem pad_free (F : Space n → Space n) :
    Period.Free (FivePad.field F) ↔ Period.Free F :=
  (free_conjugate (FivePad.conjugate F)).trans (free_product 1 F)

theorem pad_equilibrium (h : ∀ x, F x = 0 → x = 0) :
    ∀ x, FivePad.field F x = 0 → x = 0 := by
  intro x hx
  have hc := FivePad.conjugate F x
  rw [hx,map_zero] at hc
  apply (Padding.split n).injective
  rw [map_zero]
  have he : (-10:ℝ) • (Padding.split n x).2 = 0 := congrArg Prod.snd hc.symm
  exact Prod.ext (h _ (congrArg Prod.fst hc.symm)) ((smul_eq_zero.mp he).resolve_left (by norm_num))

theorem pad_promised (h : Period.Promised F) : Period.Promised (FivePad.field F) :=
  ⟨(FivePad.ls F).mpr h.1,FivePad.complete h.2.1,pad_equilibrium h.2.2⟩

def EuclideanBound (K : ℝ) (F : Space n → Space n) : Prop :=
  ∀ x γ, ODE.Solves F x γ → ∀ t, 0 ≤ t → Stability.radius (γ t) ≤ K * Stability.radius x

theorem pad_growth (hk : 1 ≤ K) (h : EuclideanBound K F) :
    EuclideanBound K (FivePad.field F) := by
  intro x γ hγ t ht
  obtain ⟨ha,hb⟩ := Pad.project (PowerPadding.change_coordinates (FivePad.conjugate F) hγ)
  refine PowerPadding.growth hk (h _ _ ha t ht) ?_
  have he : (γ t).2 0 = Real.exp (-10*t) * x.2 0 := congrFun (hb _ ht) 0
  rw [he,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))

theorem pad_smooth (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (FivePad.field F) :=
  (Padding.split n).symm.contDiff.comp ((Pad.smooth 1 h).comp (Padding.split n).contDiff)

theorem pad_jet (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (he : ∀ i ≤ k, iteratedFDeriv ℝ i F 0 = iteratedFDeriv ℝ i G 0) :
    ∀ i ≤ k, iteratedFDeriv ℝ i (FivePad.field F) 0 =
      iteratedFDeriv ℝ i (FivePad.field G) 0 := by
  let L := (ContinuousLinearMap.fst ℝ (Space n) (Extra 1)).comp
    (Padding.split n).toContinuousLinearMap
  let u := fun x => (-10:ℝ) • (Padding.split n x).2
  have hu : ContDiff ℝ ∞ u := (contDiff_snd.comp (Padding.split n).contDiff).const_smul _
  have ha : ContDiff ℝ ∞ (F ∘ L) := hf.comp L.contDiff
  have hb : ContDiff ℝ ∞ (G ∘ L) := hg.comp L.contDiff
  intro i hi
  change iteratedFDeriv ℝ i ((Padding.split n).symm ∘ fun x => ((F ∘ L) x,u x)) 0 =
    iteratedFDeriv ℝ i ((Padding.split n).symm ∘ fun x => ((G ∘ L) x,u x)) 0
  rw [(Padding.split n).symm.iteratedFDeriv_comp_left,
    (Padding.split n).symm.iteratedFDeriv_comp_left,
    iteratedFDeriv_prodMk ha.contDiffAt hu.contDiffAt (by simp),
    iteratedFDeriv_prodMk hb.contDiffAt hu.contDiffAt (by simp),
    L.iteratedFDeriv_comp_right hf _ (by simp),L.iteratedFDeriv_comp_right hg _ (by simp),
    map_zero,he i hi]

@[simp] theorem extend_zero_count (F : Space n → Space n) :
    extend F 0 = F := rfl

@[simp] theorem extend_succ (F : Space n → Space n) (m : ℕ) :
    extend F (m+1) = FivePad.field (extend F m) := rfl

theorem extend_ls (F : Space n → Space n) (m : ℕ) : ODE.LS (extend F m) ↔ ODE.LS F := by
  induction m with
  | zero => exact Iff.rfl
  | succ m ih => exact (FivePad.ls (extend F m)).trans ih

theorem extend_las (F : Space n → Space n) (m : ℕ) : ODE.LAS (extend F m) ↔ ODE.LAS F := by
  induction m with
  | zero => exact Iff.rfl
  | succ m ih => exact (FivePad.las (extend F m)).trans ih

theorem extend_gas (F : Space n → Space n) (m : ℕ) : ODE.GAS (extend F m) ↔ ODE.GAS F := by
  induction m with
  | zero => exact Iff.rfl
  | succ m ih => exact (FivePad.gas (extend F m)).trans ih

theorem extend_free (F : Space n → Space n) (m : ℕ) :
    Period.Free (extend F m) ↔ Period.Free F := by
  induction m with
  | zero => exact Iff.rfl
  | succ m ih => exact (pad_free (extend F m)).trans ih

theorem extend_zero (h : F 0 = 0) (m : ℕ) : extend F m 0 = 0 := by
  induction m with
  | zero => exact h
  | succ m ih => exact FivePad.zero ih

theorem extend_equilibrium (h : ∀ x, F x = 0 → x = 0) (m : ℕ) :
    ∀ x, extend F m x = 0 → x = 0 := by
  induction m with
  | zero => exact h
  | succ m ih => exact pad_equilibrium ih

theorem extend_sole (h : ∀ x, F x = 0 ↔ x = 0) (m : ℕ) :
    ∀ x, extend F m x = 0 ↔ x = 0 := by
  intro x
  exact ⟨extend_equilibrium (fun x => (h x).mp) m x,
    fun hx => hx.symm ▸ extend_zero ((h 0).mpr rfl) m⟩

theorem extend_forward (h : ∀ x, ∃ γ, ODE.Solves F x γ) (m : ℕ) :
    ∀ x, ∃ γ, ODE.Solves (extend F m) x γ := by
  induction m with
  | zero => exact h
  | succ m ih => exact FivePad.complete ih

theorem extend_promised (h : Period.Promised F) (m : ℕ) :
    Period.Promised (extend F m) :=
  ⟨(extend_ls _ m).mpr h.1,extend_forward h.2.1 m,extend_equilibrium h.2.2 m⟩

theorem extend_growth (hk : 1 ≤ K) (h : EuclideanBound K F) (m : ℕ) :
    EuclideanBound K (extend F m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact pad_growth hk ih

theorem extend_smooth (h : ContDiff ℝ ∞ F) (m : ℕ) :
    ContDiff ℝ ∞ (extend F m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact pad_smooth ih

theorem extend_jet (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (he : ∀ i ≤ k, iteratedFDeriv ℝ i F 0 = iteratedFDeriv ℝ i G 0) (m : ℕ) :
    ∀ i ≤ k, iteratedFDeriv ℝ i (extend F m) 0 = iteratedFDeriv ℝ i (extend G m) 0 := by
  induction m with
  | zero => exact he
  | succ m ih => exact pad_jet (extend_smooth hf m) (extend_smooth hg m) ih

end Stability.Slit
