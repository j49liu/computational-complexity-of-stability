import Stability.Section06.PeriodSegmentTransverse

/-! # Reference paths satisfying all six crossing conditions -/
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

theorem nil_constant (s : Pull.System x y) (t : ℝ) :
    (word s [] t).1 = basepoint x y := by
  rcases word_local s [] t with ⟨l,h⟩|⟨l,i,r,h,_⟩
  · exact congrArg Prod.fst h.self_of_nhds
  · simp at h

theorem Installed.paths (h : v.Installed s r X Y) (hi : v.Isolated) (hw : Width b (rho^m) η)
    (h₀ : ∀ F, Cuts F → F (basepoint x y) ≠ 0) (hs : ∀ i, SafeLoop (loop s i)) :
    ∃ S, v.work v.rooms ⊆ S ∧ Paths S r := by
  obtain ⟨V,A,hv,ha,hb,he,hdis,hend,hc⟩ := h.cover hi hw
  let S := V ∪ ⋃ j, A j
  have local_eq (q : U) (hq : q ∈ S) :
      ∃ w, ∀ᶠ u in 𝓝 q, r u = (word s w (ticker u)).1 := by
    rcases hq with hq|hq
    · exact ⟨[],(hv.eventually_mem hq).mono fun _ hu => (hb _ hu).trans (nil_constant s _).symm⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hq
    exact ⟨_,((ha j).eventually_mem hj).mono (he j)⟩
  have regular (q : U) (hq : q ∈ S) :
      ContDiffAt ℝ 1 r q ∧ OnCurves (r q) ∧ r q ∈ Surface ∧
        (r q .radius₁ ≠ 0 ∨ r q .radius₂ ≠ 0) := by
    obtain ⟨w,hq⟩ := local_eq q hq
    exact along_word s hs w q hq
  have nonzero (F : Z → ℝ) (hf : Cuts F) (q : U) (hq : q ∈ S) :
      F (r q) = 0 → fderiv ℝ (fun u => F (r u)) q ≠ 0 := by
    obtain ⟨w,hq⟩ := local_eq q hq
    exact transverse s h₀ hs w q hq F hf
  have parity (F B : Z → ℝ) (hf : Cuts F) :
      Parity S (fun q => F (r q)) (fun q => B (r q)) :=
    wire_parity s F B (h₀ F hf) (fun i => (hs i).levels F B hf
      (by rw [loop_zero]; exact h₀ F hf))
      (fun i t _ => (hs i).regular F hf t) r ticker ticker_cont (script p f m)
      V A hv ha hb he hdis hend
  have pair (F B : Z → ℝ) (hf : Cuts F) :
      EvenPair S (fun q => F (r q)) (fun q => B (r q)) :=
    ⟨parity F B hf,parity F (fun z => - B z) hf⟩
  have f₁ : Cuts (fun z => z .radius₁) := .inl rfl
  have f₂ : Cuts (fun z => z .radius₂) := .inr (.inl rfl)
  have f₃ : Cuts Factors.split := .inr (.inr rfl)
  exact ⟨S,hc,⟨hv.union (isOpen_iUnion ha),fun q hq => (regular q hq).1,
    fun q hq => (regular q hq).2.1,fun q hq => (regular q hq).2.2.2,
    nonzero _ f₁,nonzero _ f₂,nonzero _ f₃⟩,fun q hq => (regular q hq).2.2.1,
    pair _ (fun z => z .ordinate₁) f₁,pair _ (fun z => z .ordinate₂) f₂,
    pair _ (fun z => z .radius₁ * z .radius₂) f₃⟩

end WireEmbedding
end Stability.Period.Routing.Chart.Segment
