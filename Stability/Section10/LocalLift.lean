import Stability.Section10.TrackingLipschitz
import Plane.Orbit

/-! ## Local stability in the centered variables of Theorem 10.1

Only the auxiliary cutoff equations must have global solutions. Their
agreement with the original equations is used inside an open ball.
MomentCutoff and MomentSmall construct the required auxiliary
trajectories and the small reference field. -/
noncomputable section
namespace Stability.Tracking
open Plane Real Filter Set Topology

variable {E C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {f : E → E} {F : E × C → E × C}

structure Cutoff (f : E → E) (F : E × C → E × C) where
  g : E → E
  G : ℝ × E → E
  l : ℝ
  K : ℝ
  R : ℝ
  small : l < 1
  pos : 0 ≤ K
  radius : 0 < R
  lip : LocallyLipschitz F
  local_g : LocallyLipschitz g
  agree : ∀ x, ‖x‖ < R → g x = f x
  flow : ∀ p, ODE.Solves g p (fun t => G (t,p))
  group : ∀ s t p, G (s, G (t,p)) = G (s+t,p)
  spatial : ∀ s p q, dist (G (s,p)) (G (s,q)) ≤ exp (l*|s|) * dist p q
  velocity : ∀ p, HasDerivAt (fun t => G (t,p)) (g p) 0
  modified : ∀ u : E × C, ∃ (x h : ℝ → E) (c : ℝ → C),
    x 0 = u.1 ∧ (∀ t, 0 ≤ t → HasDerivAt x (g (x t) + h t) t) ∧
    (∀ t, 0 ≤ t → ‖h t‖ ≤ K * ‖u.2‖ * exp (-2*t)) ∧
    (∀ t, 0 ≤ t → ‖c t‖ ≤ ‖u.2‖ * exp (-2*t)) ∧
    ((∀ t, 0 ≤ t → ‖(x t,c t)‖ < R) → ODE.Solves F u (fun t => (x t,c t)))

namespace Cutoff
variable (A : Cutoff f F)

omit [CompleteSpace E] in
theorem follows {p : E} {γ : ℝ → E} (h : ODE.Solves f p γ)
    (hs : ∀ t, 0 ≤ t → ‖γ t‖ < A.R) :
    ∀ t, 0 ≤ t → γ t = A.G (t,p) := by
  have hg : ODE.Solves A.g p γ := by
    refine ⟨h.1,fun t ht => ?_⟩
    change HasDerivWithinAt γ (A.g (γ t)) (Ici 0) t
    rw [A.agree _ (hs _ ht)]
    exact h.2 _ ht
  exact fun t ht => hg.unique (A.flow p) A.local_g ht

include A in
theorem shadow (hs : ODE.LS f) {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : E × C, ‖u‖ < δ →
      ∃ (η : ℝ → E × C) (p : E) (γ : ℝ → E), ODE.Solves F u η ∧
        ‖p‖ < b ∧ ODE.Solves f p γ ∧ (∀ t, 0 ≤ t → ‖η t‖ < ε) ∧
        Tendsto (fun t => dist (η t) (γ t,0)) atTop (𝓝 0) := by
  let a := min ε A.R / 2
  have ha : 0 < a := half_pos (lt_min hε A.radius)
  have har : a < A.R := (half_lt_self (lt_min hε A.radius)).trans_le (min_le_right _ _)
  obtain ⟨d,hd,hd'⟩ := hs a ha
  let B : E × C → ℝ := fun u => A.K * ‖u.2‖ / (2-A.l)
  have hc : Continuous B := by unfold B; fun_prop
  have hsmall : ∀ᶠ u : E × C in 𝓝 0,
      ‖u.1‖ + B u < min b d ∧ B u < a ∧ ‖u.2‖ < a := by
    have z : B 0 = 0 := by simp [B]
    exact (((continuous_fst.norm.add hc).continuousAt.eventually
      (gt_mem_nhds (by simpa [z] using lt_min hb hd : ‖(0:E × C).1‖ + B 0 < min b d))).and
      ((hc.continuousAt.eventually (gt_mem_nhds (by rwa [z] : B 0 < a))).and
      (continuous_snd.norm.continuousAt.eventually
        (gt_mem_nhds (by simpa using ha : ‖(0:E × C).2‖ < a)))))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hsmall
  refine ⟨δ,hδ,fun u hu => ?_⟩
  obtain ⟨hu₁,hu₂,hu₃⟩ := hδ' (y := u) (by simpa using hu)
  obtain ⟨x,h,c,hx,hdx,hh,hc',hsol⟩ := A.modified u
  obtain ⟨p,hp,he,ht⟩ := lipschitz_perturbation A.small
    (mul_nonneg A.pos (norm_nonneg u.2)) (fun p => (A.flow p).1) A.group A.spatial
    A.velocity hdx hh
  rw [hx] at hp
  have hp' : ‖p‖ < min b d := by
    rw [dist_comm,dist_eq_norm] at hp
    exact (norm_le_norm_add_norm_sub' p u.1).trans_lt
      ((add_le_add le_rfl hp).trans_lt hu₁)
  obtain ⟨⟨γ,hγ⟩,hγ'⟩ := hd' p (lt_min_iff.mp hp').2
  have hγG := A.follows hγ (fun t h => (hγ' γ hγ t h).trans har)
  have hη (t : ℝ) (ht' : 0 ≤ t) : ‖(x t,c t)‖ < min ε A.R := by
    have hc'' : ‖c t‖ < a :=
      (hc' t ht').trans_lt ((mul_le_of_le_one_right (norm_nonneg _)
        (exp_le_one_iff.mpr (by linarith))).trans_lt hu₃)
    have hx' : dist (x t) (γ t) < a := by
      rw [hγG _ ht']
      have hB : 0 ≤ B u := div_nonneg (mul_nonneg A.pos (norm_nonneg _)) (by linarith [A.small])
      exact (he _ ht').trans_lt ((mul_le_of_le_one_right hB
        (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [A.small]) ht'))).trans_lt hu₂)
    rw [dist_eq_norm] at hx'
    have hx'' := norm_le_norm_add_norm_sub' (x t) (γ t)
    rw [Prod.norm_def]
    apply max_lt
    · have := hγ' γ hγ t ht'
      unfold a at *
      linarith
    · exact hc''.trans (half_lt_self (lt_min hε A.radius))
  refine ⟨fun t => (x t,c t),p,γ,hsol (fun t h => (lt_min_iff.mp (hη _ h)).2),
    (lt_min_iff.mp hp').1,hγ,fun t h => (lt_min_iff.mp (hη _ h)).1,?_⟩
  have ht' : Tendsto (fun t => dist (x t) (γ t)) atTop (𝓝 0) := by
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 0] with t h
    rw [hγG t h]
  have ht'' : Tendsto (fun t => ‖c t‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (exp_decay ‖u.2‖ (by norm_num : (0:ℝ) < 2)) (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 0).mono hc')
  simpa [Prod.dist_eq] using ht'.max ht''

include A in
theorem ls (hs : ODE.LS f) : ODE.LS F := by
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := A.shadow hs hε zero_lt_one
  refine ⟨δ,hδ,fun u hu => ?_⟩
  obtain ⟨η,_,_,hη,_,_,he,_⟩ := h u hu
  refine ⟨⟨η,hη⟩,fun y hy t ht => ?_⟩
  rw [hy.unique hη A.lip (show t ∈ Ici 0 from ht)]
  exact he _ ht

include A in
theorem las (hf : LocallyLipschitz f) (hs : ODE.LAS f) : ODE.LAS F := by
  obtain ⟨b,hb,ha⟩ := hs.2
  obtain ⟨δ,hδ,h⟩ := A.shadow hs.1 zero_lt_one hb
  refine ⟨A.ls hs.1,δ,hδ,fun u hu => ?_⟩
  obtain ⟨η,p,γ,hη,hp,hγ,_,ht⟩ := h u hu
  obtain ⟨z,hz,hz'⟩ := ha p hp
  have hγ' : Tendsto γ atTop (𝓝 0) := hz'.congr'
    ((eventually_ge_atTop 0).mono (fun t ht => hz.unique hγ hf (show t ∈ Ici 0 from ht)))
  refine ⟨η,hη,?_⟩
  have h' : Tendsto (fun t => (γ t,(0:C))) atTop (𝓝 0) :=
    hγ'.prodMk_nhds tendsto_const_nhds
  exact h'.congr_dist (by simp only [dist_comm _ (η _)]; exact ht)

end Cutoff

omit [CompleteSpace E] in
/-- Restriction to an invariant graph gives the converse. -/
theorem restriction
    (h : ∀ x γ, ODE.Solves F (x,0) γ → ODE.Solves f x (fun t => (γ t).1))
    (hl : LocallyLipschitz f) :
    (ODE.LS F → ODE.LS f) ∧ (ODE.LAS F → ODE.LAS f) ∧ (ODE.GAS F → ODE.GAS f) := by
  have lift (x : E) : ‖(x,(0:C))‖ = ‖x‖ := by simp [Prod.norm_def]
  have ls : ODE.LS F → ODE.LS f := by
    intro hs ε hε
    obtain ⟨δ,hδ,hb⟩ := hs ε hε
    refine ⟨δ,hδ,fun x hx => ?_⟩
    obtain ⟨⟨γ,hγ⟩,he⟩ := hb (x,0) (by rwa [lift])
    refine ⟨⟨_,h x γ hγ⟩,fun y hy t ht => ?_⟩
    rw [hy.unique (h x γ hγ) hl (show t ∈ Ici 0 from ht)]
    exact (norm_fst_le _).trans_lt (he γ hγ t ht)
  have basin (x : E) : ODE.Basin F (x,0) → ODE.Basin f x := by
    rintro ⟨γ,hγ,ht⟩
    exact ⟨_,h x γ hγ,ht.fst_nhds⟩
  refine ⟨ls,?_,fun hs => ⟨ls hs.1,fun x => basin _ (hs.2 _)⟩⟩
  rintro ⟨hs,δ,hδ,ha⟩
  exact ⟨ls hs,δ,hδ,fun x hx => basin _ (ha _ (by rwa [lift]))⟩

end Stability.Tracking
