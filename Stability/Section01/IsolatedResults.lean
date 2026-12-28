import Stability.AppendixD.Rotations
import Stability.Section01.Results
import Stability.Section11.IsolatedTaylor

/-! # The strengthened classifications in Sections 1, 3 and 11

The same domain is used for the three answers. In the Taylor case
the names also exclude polynomials. The index n+2 in these results
denotes a field on n+4 real coordinates.
-/
noncomputable section
namespace Stability.Isolation
open Plane Pad Power Scalar Rates PowerPadding

def Three (n : ℕ) (D : ℕ → Prop) :=
  CompleteOn PiThree D (fun i => ODE.LS (Poly.field n i)) ∧
  CompleteOn SigmaThree D (fun i => ODE.LAS (Poly.field n i)) ∧
  CompleteOn PiTwo D (fun i => ODE.GAS (Poly.field n i))

def Lists (n k i : ℕ) :=
  Poly.All n i ∧ Gaussian.ZeroJet k (Poly.field n i) ∧ Dynamics (Poly.field n i)

variable {n d k : ℕ} {K : ℝ}

private theorem between {A B D P : ℕ → Prop} {C : (ℕ → Prop) → Prop}
    (h : CompleteOn C A P) (hu : Upper C D P) (ha : ∀ i, A i → B i) (hb : ∀ i, B i → D i) :
    CompleteOn C B P := by
  obtain ⟨U,hU,ht⟩ := hu
  exact h.enlarge ha ⟨U,hU,fun i hi => ht i (hb i hi)⟩

theorem exact_degree (hs : Family n d k) (ha : StrongPolynomial n d k K) (hk : 1 < K) :
    Three n (Input n d k) := by
  have h (i) (hi : AttractionInput n d k K i) : Input n d k i := by
    obtain ⟨hz,hb⟩ := restricted_dynamics hk hi.1.2
    exact ⟨⟨hi.1.1,hi.2,(orbit_bound_iff _).mp hb⟩,hz⟩
  exact ⟨hs.polynomial,between ha.2.1 (Poly.upper n d).2.1 h (fun _ h => h.1.1),
    between ha.2.2 (Poly.upper n d).2.2 h (fun _ h => h.1.1)⟩

theorem lists (h : Three n (Input n d k)) : Three n (Lists n k) := by
  have he (i) (hi : Input n d k i) : Lists n k i :=
    ⟨hi.1.1.1,hi.1.2.1,hi.2,(orbit_bound_iff _).mpr hi.1.2.2⟩
  have hu (i) (hi : Lists n k i) : Poly.All n i := hi.1
  obtain ⟨s,l,g⟩ := Poly.all_upper n
  exact ⟨between h.1 s he hu,between h.2.1 l he hu,between h.2.2 g he hu⟩

theorem theorem_3_1 (k : ℕ) :
    ∃ d₀, ∀ n, (∀ d ≥ d₀, Family (n+2) d k ∧
      CompleteOn PiThree (Input (n+2) d k) (fun i => ODE.LS (Poly.field (n+2) i))) ∧
      CompleteOn PiThree (Entire (n+2) k) (Taylor.Holds (n := n+2) ODE.LS) :=
  higher_of_four (general_four k)

theorem theorem_1_1 (k : ℕ) :
    ∃ d₀, ∀ n, Three (n+2) (Lists (n+2) k) ∧ Analytic (n+2) k ∧
      ∀ d ≥ d₀, Three (n+2) (Input (n+2) d k) := by
  obtain ⟨a,ha⟩ := proposition_D_1.1 k
  have hk : (1:ℝ) < 2 := by norm_num
  obtain ⟨b,hb⟩ := Stability.theorem_1_1 hk k
  refine ⟨max a b,fun n => ?_⟩
  have hs := ha n _ (le_max_left a b)
  have ht := ((hb n).2.2.2.2 _ (le_max_right a b)).2
  exact ⟨lists (exact_degree hs ht hk),analytic hs ht hk,fun d hd =>
    exact_degree (ha n d (by omega)) (((hb n).2.2.2.2 d (by omega)).2) hk⟩

/-- The two attraction promises can in addition require the prescribed
growth constant K. The LS promise uses only bounded forward images. -/
theorem corollary_11_1 (hk : 1 < K) (n k : ℕ) :
    Analytic (n+2) k ∧ StrictTaylor.Conclusions (n+2) k K := by
  obtain ⟨_,h⟩ := theorem_1_1 k
  exact ⟨(h n).2.1,Stability.corollary_11_1 hk n k⟩

end Stability.Isolation
