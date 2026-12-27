import Stability.Section07.Forms
import Stability.Section03.DegreeBoost

/-! Degree bookkeeping for vector-valued templates. A nonzero value
of the highest homogeneous layer witnesses exact degree even when
several entries of a list have the same exponent. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Pulses.Word Coding

def VectorForm (d : ℕ) (F : Family) :=
  ∀ i : Fin 4, Form d (fun a x => coord (F a x) i)

def Supported (s : ℕ → Prop) (F : Family) :=
  ∃ l : Template.Table 2, (∀ p ∈ l, s (degree p.1)) ∧ Template.eval l = F

variable {d m : ℕ} {F G : Family} {f : ScalarFamily} {s t : ℕ → Prop}

namespace VectorForm

theorem identity : VectorForm 1 (fun _ x => x) := Form.axis

theorem add (hf : VectorForm d F) (hg : VectorForm d G) :
    VectorForm d (fun a x => F a x + G a x) := by
  intro i
  exact ((hf i).add (hg i)).congr fun a x => by simp [coord]

theorem sub (hf : VectorForm d F) (hg : VectorForm d G) :
    VectorForm d (fun a x => F a x - G a x) := by
  intro i
  exact ((hf i).sub (hg i)).congr fun a x => by simp [coord]

theorem smul (h : Form m f) (hf : VectorForm d F) :
    VectorForm (m+d) (fun a x => f a x • F a x) := by
  intro i
  exact (h.mul (hf i)).congr fun a x => by simp [coord]

theorem inner (hf : VectorForm d F) :
    Form (1+d) (fun a x => dot x (F a x)) :=
  Form.sum (F := fun i a x => coord x i * coord (F a x) i) _
    (fun i _ => (Form.axis i).mul (hf i))

theorem scale (hf : VectorForm d F) (a t : ℝ) (x : E) :
    F a (t • x) = t^d • F a x := by
  apply (sep 2).symm.injective
  funext i
  rw [map_smul]
  exact (hf i).scale a t x

theorem continuous (hf : VectorForm d F) : Continuous (Function.uncurry F) := by
  have h : Continuous (fun p : ℝ × E => (sep 2).symm (F p.1 p.2)) :=
    continuous_pi (fun i => (hf i).continuous)
  change Continuous (fun p : ℝ × E => F p.1 p.2)
  simpa only [Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using (sep 2).continuous.comp h

theorem supported (hf : VectorForm d F) (hs : s d) : Supported s F := by
  obtain ⟨l₀,d₀,h₀⟩ := (hf 0).template (vector 1 0 0 0)
  obtain ⟨l₁,d₁,h₁⟩ := (hf 1).template (vector 0 1 0 0)
  obtain ⟨l₂,d₂,h₂⟩ := (hf 2).template (vector 0 0 1 0)
  obtain ⟨l₃,d₃,h₃⟩ := (hf 3).template (vector 0 0 0 1)
  refine ⟨l₀++l₁++l₂++l₃,?_,?_⟩
  · intro p hp
    suffices he : degree p.1 = d by rwa [he]
    simp only [List.mem_append] at hp
    exact hp.elim (fun h => h.elim (fun h => h.elim (d₀ p) (d₁ p)) (d₂ p)) (d₃ p)
  funext a x
  rw [Coding.append,Coding.append,Coding.append,h₀,h₁,h₂,h₃]
  apply coords_injective
  simp [coords,vector,Power.read,-Encodable.encode_prod_val]
  all_goals exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩

end VectorForm

namespace Supported

theorem congr (h : Supported s F) (he : ∀ a x, F a x = G a x) : Supported s G :=
  (show F = G from funext fun a => funext (he a)) ▸ h

theorem add (h : Supported s F) (g : Supported s G) :
    Supported s (fun a x => F a x + G a x) := by
  obtain ⟨l,hl,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  exact ⟨l++v,fun p hp => (List.mem_append.mp hp).elim (hl p) (hv p),
    funext fun a => funext fun x => Coding.append _ _ _ _⟩

theorem sum {ι : Type} {Z : ι → Family} (v : Finset ι) (h : ∀ i ∈ v, Supported s (Z i)) :
    Supported s (fun a x => ∑ i ∈ v, Z i a x) := by
  classical
  induction v using Finset.induction_on with
  | empty => exact ⟨[],by simp,by funext a x; simp [Template.eval]⟩
  | @insert i v hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem at_degree {l : Template.Table 2} (h : ∀ p ∈ l, s (degree p.1))
    (q : QCode) (k : Multi 2) (hn : ¬s (degree k)) :
    Power.read (Poly.coeff (Template.specialize l q) k) = 0 := by
  by_contra hc
  obtain ⟨v,hv⟩ := Degree.occurs _ _ hc
  obtain ⟨p,hp,he⟩ := List.mem_map.mp hv
  exact hn ((show p.1 = k from congrArg Prod.fst he) ▸ h p hp)

theorem exact_layer (hf : VectorForm d F) (hg : Supported (· < d) G)
    (a : ℕ → QCode) (hne : ∀ e, F (val (a e)) ≠ 0) :
    ∃ l : Template.Table 2, (∀ b x, Template.eval l b x = F b x + G b x) ∧
      ∀ e, Poly.ExactDegree d (Template.specialize l (a e)) := by
  obtain ⟨u,hu,he⟩ := hf.supported (s := (· = d)) rfl
  obtain ⟨v,hv,hv'⟩ := hg
  refine ⟨u++v,fun b x => by rw [Coding.append,he,hv'],fun e => ?_⟩
  have hex : ∃ k, Power.read (Poly.coeff (Template.specialize u (a e)) k) ≠ 0 := by
    by_contra! h
    apply hne e
    rw [← he,← Template.evaluate]
    funext x
    have h' := Poly.represents (Template.specialize u (a e)) x
    simp only [h,smul_zero] at h'
    exact h'.unique hasSum_zero
  have hj : Template.specialize (u++v) (a e) =
      Template.specialize u (a e) ++ Template.specialize v (a e) := List.map_append
  rw [hj]
  constructor
  · intro k hk
    rw [Degree.join_coeff,at_degree (s := (· = d)) hu _ k (by omega),at_degree (s := (· < d)) hv _ k (by omega),zero_add]
  obtain ⟨k,hk⟩ := hex
  have hd : degree k = d := by_contra (fun h => hk (at_degree (s := (· = d)) hu _ k h))
  exact ⟨k,hd,by rwa [Degree.join_coeff,at_degree (s := (· < d)) hv _ k (by omega),add_zero]⟩

end Supported
end Stability.Radial.Lift
