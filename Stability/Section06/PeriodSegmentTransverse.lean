import Stability.Section06.PeriodSegmentCover
import Stability.Section06.PeriodSegmentParity
import Stability.Section06.PeriodSegmentSafe

/-! # Transversality on the common open neighborhood -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
variable {b : ℕ} {R η : ℝ} {e : Move b}

open Tube.Motion Filter Topology
namespace WireEmbedding
variable {I A : Type} {p : Wire.Block I A} {f : Transfer.Letter I A ≃ Letter b}
  {m : ℕ} {x y : ℝ} {s : Pull.System x y} {K N : Set U}
  {T : Set (U × Form)} {d : Success} {r : U → Z}
  {X Y : U → ℝ} {v : WireEmbedding p f (rho^m) η}

theorem word_point (s : Pull.System x y) (w : List Loop) (t : ℝ) :
    ∃ i u, u ∈ Picard.I ∧ (word s w t).1 = loop s i u := by
  rcases word_local s w t with ⟨l,hl⟩|⟨l,i,_,_,he⟩
  · exact ⟨.base,0,left_mem_Icc.mpr zero_le_one,
      (congrArg Prod.fst hl.self_of_nhds).trans (loop_zero s _).symm⟩
  exact ⟨i,_,clock_mem w l t,congrArg Prod.fst he.self_of_nhds⟩

theorem ticker_deriv (q : U) : HasFDerivAt ticker ((16/14:ℝ) • vertical) q := by
  have eq : ticker = fun u => (16/14:ℝ) * vertical u := by
    ext1 u
    change 16*u 2/14 = 16/14*u 2
    ring
  rw [eq]
  exact vertical.hasFDerivAt.const_mul _

theorem ticker_ne : vertical ≠ 0 := by
  intro h
  have ht : (1:ℝ) = 0 := DFunLike.congr_fun h (fun _ => 1)
  norm_num at ht

theorem transverse (s : Pull.System x y) (h₀ : ∀ F, Cuts F → F (basepoint x y) ≠ 0)
    (hs : ∀ i, SafeLoop (loop s i)) (w : List Loop) (q : U)
    (he : ∀ᶠ u in 𝓝 q, r u = (word s w (ticker u)).1)
    (F : Z → ℝ) (hf : Cuts F) (ht : F (r q) = 0) :
    fderiv ℝ (fun u => F (r u)) q ≠ 0 := by
  rw [he.self_of_nhds] at ht
  obtain ⟨d,hd,hg⟩ := word_deriv s F (h₀ _ hf)
    (fun i t _ => (hs i).regular _ hf t) w (ticker q) ht
  have hp : HasFDerivAt (fun u => F (r u)) (d • ((16/14:ℝ) • vertical)) q :=
    (hg.comp_hasFDerivAt q (ticker_deriv q)).congr_of_eventuallyEq (he.mono fun _ hu => congrArg F hu)
  rw [hp.fderiv]
  exact smul_ne_zero hd (smul_ne_zero (by norm_num) ticker_ne)

theorem along_word (s : Pull.System x y) (hs : ∀ i, SafeLoop (loop s i))
    (w : List Loop) (q : U) (he : ∀ᶠ u in 𝓝 q, r u = (word s w (ticker u)).1) :
    ContDiffAt ℝ 1 r q ∧ OnCurves (r q) ∧ r q ∈ Surface ∧
      (r q .radius₁ ≠ 0 ∨ r q .radius₂ ≠ 0) := by
  refine ⟨((word_smooth s w).contDiffAt.comp q
    (show ContDiffAt ℝ 1 ticker q by unfold ticker; fun_prop)).congr_of_eventuallyEq he,?_⟩
  obtain ⟨i,t,ht,hi⟩ := word_point s w (ticker q)
  rw [he.self_of_nhds,hi]
  have hv := (s.based i).path _ ht
  exact ⟨⟨by simpa [loop,chart,Pull.k] using hv.one,hv.four⟩,hv.pos,(hs i).disjoint t⟩

end WireEmbedding
end Stability.Period.Routing.Chart.Segment
