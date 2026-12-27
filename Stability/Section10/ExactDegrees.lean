import Stability.Section10.ExactFamily
import Stability.Section10.DegreePadding
import Stability.Section10.MomentLeading

/-! # Corollary 10.2 from the family of Theorem 9.1

The bound on dimension is independent of the target degree. The list
index m represents physical dimension m+2. -/
noncomputable section
namespace Stability.DegreePad
open Plane Pad Power Scalar Rates
variable {n m d D : ℕ}

open Moments.Polynomial (rows Leading)

theorem Source.degrees (h : Source n D) (hd : 2 ≤ D)
    (hm : (n+2+D).choose D - 1 ≤ m) (hd' : 2 ≤ d) :
    Family m d ∧ Classification m (Promise m d) ∧ Classification m (Poly.Domain m d) := by
  obtain ⟨k,hk,hq⟩ := h.quadratic hd
  obtain ⟨g,hg,he⟩ := padding (show k+2 ≤ m by omega) hd'
  have hf := hq.move hg he
  exact ⟨hf,hf.classify _ (fun _ h => h) (fun _ h => h.1),
    hf.classify _ (fun _ h => h.1) (fun _ h => h)⟩

theorem exact_degrees (hd : 2 ≤ D) (g : ℕ → ℕ) (hg : Computable g)
    (h : ∀ e, Poly.Domain n D (g e) ∧ HasFDerivAt (𝕜 := ℝ) (Poly.field n (g e)) 0 0 ∧
      Leading D (rows n (g e)) ∧ Trivial (Poly.field n (g e)) ∧ ODE.LS (Poly.field n (g e)) ∧
      (ODE.LAS (Poly.field n (g e)) ↔ Index.Cofinite e) ∧
      (ODE.GAS (Poly.field n (g e)) ↔ Index.Total e)) :
    ∀ m ≥ (n+2+D).choose D - 1, ∀ d ≥ 2,
      Family m d ∧ Classification m (Promise m d) ∧ Classification m (Poly.Domain m d) := by
  have hs : Source n D := by
    refine ⟨g,hg,fun e => ?_⟩
    obtain ⟨hv,hz,hl,hr⟩ := h e
    exact ⟨hv,hz,hl.inward hd,hr⟩
  exact fun _ hm _ hd' => hs.degrees hd hm hd'

end Stability.DegreePad
