import Stability.AppendixD.Compiler.Expansion
import Stability.AppendixD.Compiler.Degree

/-!
# Compiling the four rows to exact-degree polynomial codes

All lower degree bounds are uniform in the input index. The equilibrium
check uses the two angular coefficients only where the common radial rate
vanishes. The top homogeneous layers are tested at the same fixed point
in the interior for every input.
-/
noncomputable section
namespace Stability.Isolation.Compiler.Cleared
open Plane Filter Stability.Isolation.Geometry

variable {p : Cleared} {ℓ e i : ℕ}

theorem first_hom (p : Cleared) (ℓ e : ℕ) :
    Homogeneous (2*ℓ+1) (p.first ℓ e) :=
  layer_homogeneous p.low_sphere p.den p.v_sphere _ _

theorem second_hom (p : Cleared) (ℓ e : ℕ) :
    Homogeneous (2*ℓ+3) (p.second ℓ e) := by
  rw [show 2*ℓ+3 = 2*(ℓ+1)+1 by omega]
  exact layer_homogeneous p.middle_sphere Sphere.zero Sphere.zero _ _

theorem third_hom (p : Cleared) (ℓ e : ℕ) :
    Homogeneous (2*ℓ+5) (p.third ℓ e) := by
  rw [show 2*ℓ+5 = 2*(ℓ+2)+1 by omega]
  exact layer_homogeneous p.high_sphere Sphere.zero Sphere.zero _ _

theorem fourth_hom (p : Cleared) (ℓ e : ℕ) :
    Homogeneous (2*ℓ+6) (p.fourth ℓ e) := by
  rw [show 2*ℓ+6 = 2*(ℓ+2)+1+1 by omega]
  exact correction_homogeneous p.loss_sphere _ _

theorem Valid.third_ne (v : p.Valid) (ℓ e : ℕ) : p.third ℓ e witness ≠ 0 := by
  apply nonzero_layer witness_ne
  have := v.s_pos e
  have := v.d_pos e
  unfold high H
  rw [sub_ne_zero]
  exact ne_of_lt (by positivity)

theorem Valid.fourth_ne (v : p.Valid) (ℓ e : ℕ) : p.fourth ℓ e witness ≠ 0 := by
  apply nonzero_correction witness_ne witness_pos.2.1 (by norm_num [witness])
  exact pow_ne_zero _ (v.s_pos e).ne'

theorem Valid.odd_domain (v : p.Valid) (h : p.Printed ℓ)
    (he : Poly.field 2 i = (p.general false ℓ e).field) : Poly.Domain 2 (2*ℓ+5) i := by
  have ha : Below (2*ℓ+5) (p.first ℓ e + p.second ℓ e) :=
    (h.one.below (p.first_hom _ _) (by omega)).add (h.two.below (p.second_hom _ _) (by omega))
  exact ⟨by rw [he,Model.field_zero],
    ha.exact h.three (p.third_hom _ _) ⟨witness,v.third_ne _ _⟩ (by omega)
      (he.trans (p.odd_eq _ _))⟩

theorem Valid.even_domain (v : p.Valid) (h : p.Printed ℓ)
    (he : Poly.field 2 i = (p.general true ℓ e).field) : Poly.Domain 2 (2*ℓ+6) i := by
  have ha : Below (2*ℓ+6) (p.general false ℓ e).field := by
    rw [p.odd_eq]
    exact ((h.one.below (p.first_hom _ _) (by omega)).add
      (h.two.below (p.second_hom _ _) (by omega))).add
        (h.three.below (p.third_hom _ _) (by omega))
  exact ⟨by rw [he,Model.field_zero],
    ha.exact h.four (p.fourth_hom _ _) ⟨witness,v.fourth_ne _ _⟩ (by omega)
      (he.trans (p.even_eq _ _))⟩

theorem Valid.hom_domain (v : p.Valid)
    (he : Poly.field 2 i = (p.homogeneous ℓ e).field) : Poly.Domain 2 (2*ℓ+1) i := by
  apply Poly.homogeneous_domain (by omega) (by rw [he]; exact p.hom_homogeneous _ _)
  exact ⟨witness,by rw [he]; exact mt (Model.only_zero (v.homogeneous _ _) _) witness_ne⟩

def degree (even : Bool) (ℓ : ℕ) := if even then 2*ℓ+6 else 2*ℓ+5

def GeneralCode (p : Cleared) (k ℓ : ℕ) (even : Bool) :=
  ∃ g : ℕ → ℕ, Computable g ∧ ∀ e,
    Poly.field 2 (g e) = (p.general even ℓ e).field ∧
    Poly.Domain 2 (degree even ℓ) (g e) ∧
    Gaussian.ZeroJet k (Poly.field 2 (g e)) ∧
    (∀ x, Poly.field 2 (g e) x = 0 → x = 0)

def HomCode (p : Cleared) (ℓ : ℕ) :=
  ∃ g : ℕ → ℕ, Computable g ∧ ∀ e,
    Poly.field 2 (g e) = (p.homogeneous ℓ e).field ∧
    Poly.Domain 2 (2*ℓ+1) (g e) ∧
    Homogeneous (2*ℓ+1) (Poly.field 2 (g e)) ∧
    (∀ x, Poly.field 2 (g e) x = 0 → x = 0)

theorem Valid.hom_code (v : p.Valid) : ∀ᶠ ℓ : ℕ in atTop, p.HomCode ℓ := by
  filter_upwards [p.hom_lists] with ℓ hl
  obtain ⟨g,hg,he⟩ := hl.encode
  exact ⟨g,hg,fun e => ⟨he e,v.hom_domain (he e),
    by rw [he]; exact p.hom_homogeneous _ _,
    by rw [he]; exact Model.only_zero (v.homogeneous _ _)⟩⟩

theorem Valid.general_code (v : p.Valid) (k : ℕ) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ even, p.GeneralCode k ℓ even := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 p.printed
  filter_upwards [eventually_ge_atTop (k+a)] with ℓ hℓ
  intro even
  have ht := ha ℓ (by omega)
  obtain ⟨g,hg,he⟩ := (ht.lists even).encode
  refine ⟨g,hg,fun e => ⟨he e,?_,?_,?_⟩⟩
  · cases even
    · exact v.odd_domain ht (he e)
    exact v.even_domain ht (he e)
  · rw [he]
    apply zero_jet_of_shift (e := e) ((ha (ℓ-k) (by omega)).lists even) _ (Model.field_zero _)
    intro x
    have := p.shift p.genU even k (ℓ-k) e x
    rw [Nat.add_sub_cancel' (by omega)] at this
    exact this
  rw [he]
  exact Model.only_zero (v.general _ _ _)

theorem Valid.hom_degrees (v : p.Valid) :
    ∃ d₀, ∀ d ≥ d₀, Odd d → ∃ ℓ, d = 2*ℓ+1 ∧ p.HomCode ℓ := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 v.hom_code
  refine ⟨2*a+1,?_⟩
  rintro d hd ⟨ℓ,rfl⟩
  exact ⟨ℓ,rfl,ha ℓ (by omega)⟩

theorem Valid.general_degrees (v : p.Valid) (k : ℕ) :
    ∃ d₀, ∀ d ≥ d₀, ∃ ℓ even, d = degree even ℓ ∧ p.GeneralCode k ℓ even := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (v.general_code k)
  refine ⟨2*a+5,fun d hd => ?_⟩
  rcases Nat.even_or_odd d with ⟨m,hm⟩|⟨m,hm⟩
  · exact ⟨m-3,true,by simp [degree]; omega,ha _ (by omega) _⟩
  exact ⟨m-2,false,by simp [degree]; omega,ha _ (by omega) _⟩

end Stability.Isolation.Compiler.Cleared
