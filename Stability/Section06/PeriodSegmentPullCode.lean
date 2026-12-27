import Stability.Section06.PeriodSegmentPullMotion
import Stability.Section06.PeriodSegmentTube

/-! Tube coordinates for the corrected response. Undo the short
connector, invert the nominal response and subtract the transverse
parameter. The error on the nominal chart is zero. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Stack Routing.Cross
open Stability.Period.Section (E code Control)
open Stability.Period.Routing.Chart.Tube (Box)
open scoped ContDiff

variable {b m : ℕ} {R η : ℝ} {N : Set U} {e : Move b}
    {K : Set U} {M : Set (U × Form)} {d : Success} {L : Poly}
    {n : Realized d K M L} {p : U → Z} {a : Actions}

theorem undo_self (z : Z) (u : ℝ × ℝ) : undo z z u = u := by
  by_cases h : Fits z z
  · symm
    apply (h.undo_iff _ _).mp
    rw [Pull.Param.travel_cons]
    refine ⟨u,⟨fun _ => u.1,fun _ => u.2,rfl,rfl,fun t ht => ?_⟩,rfl⟩
    have hs : Pull.Param.Still (short z z) := by
      have hl (s : ℝ) : line z z s = z := by rw [line,← add_smul,sub_add_cancel,one_smul]
      intro s _
      simp [short,coords,hl]
    let A := (short z z).law 1 t
    have hm : Pull.mat A = 0 := hs.zero h.path ht
    have h₀ : A.a = 0 := congrArg (fun M : Pull.Mat => M 0 0) hm
    have h₁ : A.b = 0 := congrArg (fun M : Pull.Mat => M 0 1) hm
    have h₂ : A.c = 0 := congrArg (fun M : Pull.Mat => M 1 0) hm
    have h₃ : A.p = 0 := congrArg (fun M : Pull.Mat => M 0 2) hm
    have h₄ : A.q = 0 := congrArg (fun M : Pull.Mat => M 1 2) hm
    change HasDerivAt _ (A.row₁ _ _) _ ∧ HasDerivAt _ (A.row₂ _ _) _
    simp [Law.row₁,Law.row₂,Law.lin₁,Law.lin₂,h₀,h₁,h₂,h₃,h₄,hasDerivAt_const]
  simp [undo,h]

def decoder (ι : Box → U) (p : U → Z) (A : Box → E ≃ ℝ × ℝ) (u : Tube.Data) : E :=
  (A u.1).symm (undo (p (ι u.1)) u.2.1 u.2.2) - u.1.2

theorem zero_error {ι : Box → U} {A : Box → E ≃ ℝ × ℝ} {z : Box} {X Y : U → ℝ}
    (h : (X (ι z),Y (ι z)) = A z z.2) :
    Tube.error ι (decoder ι p A) p X Y z = 0 := by
  change (A z).symm (undo (p (ι z)) (p (ι z)) (X (ι z),Y (ι z))) - z.2 = 0
  rw [undo_self,h,Equiv.symm_apply_apply,sub_self]

def corrected (n : Realized d K M L) (ι : Box → U) (p : U → Z)
    (A : Box → E ≃ ℝ × ℝ) :=
  Tube.error ι (decoder ι p A) n.F (read n.X) (read n.Y)

theorem recovered_code (n : Realized d K M L) (ι : Box → U) (p : U → Z)
    (A : Box → E ≃ ℝ × ℝ) (z : Box) :
    n.recovered p (ι z) = A z (code (corrected n ι p A) z.1 z.2) := by
  change _ = A z (z.2 + ((A z).symm (n.recovered p (ι z)) - z.2))
  rw [add_sub_cancel,Equiv.apply_symm_apply]

def respond (a : Actions) (x : E) := Stack.response a (x ∘ index)

theorem respond_injective (a : Actions) : Function.Injective (respond a) := by
  intro u v he
  exact ext fun i => congrFun (response_injective a he) i

theorem respond_act (a : Actions) (m : ℕ) (e : Move b) (u : E) :
    a.run (loops m e) (respond a u) = respond a (act (rho^m) e u) := by
  cases e with
  | idle => rfl
  | cross i d k =>
    cases i <;> simp [loops,respond,response,act,index,a.transfer_left,a.transfer_right]

theorem pair_codes (n : Realized d K M L) (p : U → Z) (a : Actions) (x : U) :
    respond a (pair (n.codes p a x)) = n.recovered p x := by
  have he : pair (n.codes p a x) ∘ index = n.codes p a x := funext (pair_index _)
  rw [respond,he,Realized.codes,Stack.restore]

def Aligned (n : Realized d K M L) (p : U → Z) (a : Actions) (s : Site N R η) : Prop :=
  ∀ x ∈ square η, pair (n.codes p a (s.embed x)) = code s.err 0 x

end Stability.Period.Routing.Chart.Segment
