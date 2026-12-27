import Stability.Section03.CodedArcs
import Stability.Section03.LSReparamDefs
import Stability.Section03.LSBounded

/-! # Physical crossings of the coded polynomial pulse

Reset the lifted clock by an integral number of turns without changing
the physical point or the lifted response phase. After this reset the
return law applies on the standard interval [0, 2π]. -/
noncomputable section
namespace Stability.Pulses.Word
open Plane Filter Topology Real Set Stability.Pulses.Lie Coordinate Rows

def Chart.reset (y : Chart) (j : ℤ) : Chart :=
  { y with
    θ := y.θ - j*c
    clock_cos := (Real.cos_sub_int_mul_two_pi y.θ j).trans y.clock_cos
    clock_sin := (Real.sin_sub_int_mul_two_pi y.θ j).trans y.clock_sin }

theorem Arc.reset {Q : Formula} {F : Four} {ℓ e : ℕ} {T : Time} {r : ℝ → Chart}
    {s u : ℝ} (h : Arc Q F ℓ e T r s u) (j : ℤ) (hs : s = (j:ℝ)*c)
    (hu : u = s + c) :
    ∃ q, Arc Q F ℓ e T q 0 c ∧ (q 0).x = (r s).x ∧ (q c).x = (r u).x := by
  let q := fun a => (r (a+s)).reset j
  have hm (a : ℝ) (ha : a ∈ Icc (0:ℝ) c) : a+s ∈ Icc s u :=
    ⟨le_add_of_nonneg_left ha.1,by rw [hu,add_comm]; exact add_le_add_right ha.2 _⟩
  refine ⟨q,⟨fun a ha => h.parameter _ (hm _ ha),fun a ha => h.time _ (hm _ ha),
    ?_,?_,?_⟩,?_,?_⟩
  · intro a ha
    change (r (a+s)).θ - j*c = a
    rw [h.clock _ (hm _ ha),← hs,add_sub_cancel_right]
  · intro a ha
    have hd : DifferentiableAt ℝ (fun x : ℝ => x+s) a := differentiableAt_id.add_const s
    exact (h.phase _ (hm _ ha)).comp (f := fun x => x + s) a hd
  · intro a ha
    have hd := (h.ode _ (hm _ ha)).scomp a ((hasDerivAt_id' a).add_const s)
    rw [one_smul] at hd
    exact hd
  · change (r (0+s)).x = _
    rw [zero_add]
  · change (r (c+s)).x = _
    rw [add_comm,hu]

namespace Coded

variable {m D J d e : ℕ} {P : MvPolynomial (Vars m) ℤ} {a : Axis m → ℕ}
  {A : Coded P a D J d} {T : ℝ}
  {p : ℝ → Point} {S : Set ℝ} {θ φ : ℝ → ℝ}

/-- Short and complete turns with the component errors used in Returns.
The threshold is independent of the phases, physical times and trajectory. -/
structure Crossings (A : Coded P a D J d) (e : ℕ) (T : ℝ) : Prop where
  large : 3 ≤ T
  pos : 0 < T
  partial_turn : ∀ s u r, Arc A.Q (A.F (A.exponent e)) (A.exponent e) e ⟨T,pos⟩ r s u →
    s ≤ u → u ≤ s + c → (r s).x.1 + 1 ≤ T →
    |(r u).x.1 - (r s).x.1| ≤ drift A.n T
  full_turn : ∀ r, Arc A.Q (A.F (A.exponent e)) (A.exponent e) e ⟨T,pos⟩ r 0 c →
    (r 0).x.1 + 2 ≤ T →
    |(r c).x.1 - (r 0).x.1 - (T^A.B)⁻¹ *
      (c^A.M * test P a D e T (r 0).x.1 (r 0).x.2)| ≤ (T^A.B)⁻¹ / 2 ∧
    |(r c).x.2 - (r 0).x.2| ≤ (T^A.B)⁻¹ * (1 / T^J) / 4

theorem error_split (B J : ℕ) (h : 3 ≤ T) :
    (T^(B+(J+3)))⁻¹ ≤ (T^B)⁻¹ / 2 ∧
    (T^(B+(J+3)))⁻¹ ≤ (T^B)⁻¹ * (1/T^J) / 4 := by
  have ht : 0 < T := by linarith
  have hJ : 1 ≤ T^J := one_le_pow₀ (by linarith)
  have hc : 4 ≤ T^3 := by
    exact le_trans (by norm_num : (4:ℝ) ≤ 3^3) (pow_le_pow_left₀ (by norm_num) h _)
  rw [pow_add,pow_add]
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right hJ (pow_pos ht 3).le]
  · field_simp
    exact hc

theorem crossings (A : Coded P a D J d) (e : ℕ) :
    ∀ᶠ T : ℝ in atTop, A.Crossings e T := by
  filter_upwards [A.returns,eventually_ge_atTop (3:ℝ),eventually_ge_atTop (e:ℝ)]
    with T hr hT he
  have ht : 0 < T := by linarith
  obtain ⟨hu,hv⟩ := hr ht e he
  refine ⟨hT,ht,?_,?_⟩
  · intro s u r h hs ht hx
    exact hu s u r h hs ht (by rwa [abs_of_pos (r s).pos])
  intro r h hx
  have hb := hv r h (by rwa [abs_of_pos (r 0).pos])
  obtain ⟨h₁,h₂⟩ := error_split A.B J hT
  rw [Prod.norm_def,max_le_iff] at hb
  simpa only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,
    sub_zero,Real.norm_eq_abs] using And.intro (hb.1.trans h₁) (hb.2.trans h₂)

theorem short (h : A.Crossings e T)
    (hl : Lifted A.Q (A.F (A.exponent e)) (A.exponent e) e ⟨T,h.pos⟩ p S θ φ)
    {s u : ℝ} (hs : s ∈ S) (hu : u ∈ S) (hsu : s ≤ u)
    (hθ : θ u ≤ θ s + c) (hx : wSq (p s) + 1 ≤ T) :
    |wSq (p u) - wSq (p s)| ≤ drift A.n T := by
  obtain ⟨r,hr,ha,hb⟩ := hl.slice s hs u hu hsu
  simpa only [ha,hb] using h.partial_turn _ _ r hr
    (hl.mono.monotoneOn hs hu hsu) hθ (by rwa [ha])

theorem whole (h : A.Crossings e T)
    (hl : Lifted A.Q (A.F (A.exponent e)) (A.exponent e) e ⟨T,h.pos⟩ p S θ φ)
    {s u : ℝ} (hs : s ∈ S) (hu : u ∈ S) (hsu : s ≤ u)
    (j : ℤ) (hj : θ s = (j:ℝ)*c) (hθ : θ u = θ s+c) (hx : wSq (p s) + 2 ≤ T) :
    |wSq (p u) - wSq (p s) - (T^A.B)⁻¹ * (c^A.M * test P a D e T (wSq (p s)) (φ s))|
      ≤ (T^A.B)⁻¹ / 2 ∧ |φ u - φ s| ≤ (T^A.B)⁻¹ * (1 / T^J) / 4 := by
  obtain ⟨r,hr,ha,hb⟩ := hl.slice s hs u hu hsu
  obtain ⟨q,hq,h₁,h₂⟩ := hr.reset j hj hθ
  simpa only [h₁,h₂,ha,hb] using h.full_turn q hq (by rwa [h₁,ha])

theorem at_section (h : A.Crossings e T)
    (hl : Lifted A.Q (A.F (A.exponent e)) (A.exponent e) e ⟨T,h.pos⟩ p S θ φ)
    (hs : Ici 0 ⊆ S) (hθ : θ 0 = 0) (hφ : φ 0 = 0)
    (hstep : ∀ t, 0 ≤ t → wSq (p t) ∈ Ico (wSq (p 0)) 1 →
      ∃ u, t < u ∧ θ u = θ t + c) :
    AtSection (test P a D e T) (c^A.M) (T^A.B)⁻¹ (1/T^J) (fun t => wSq (p t)) := by
  refine ⟨fun n t ψ => θ t = (n:ℝ)*c ∧ φ t = ψ,⟨by simp [hθ],hφ⟩,?_⟩
  rintro n t ψ _ ⟨ht,rfl⟩ ht' hx _
  obtain ⟨u,hu,he⟩ := hstep _ ht' hx
  refine ⟨u,φ u,hu,⟨?_,rfl⟩,?_⟩
  · rw [he,ht,Nat.cast_succ]
    ring
  · exact whole h hl (hs ht') (hs (ht'.trans hu.le)) hu.le n (by simpa using ht) he
      (by linarith [hx.2,h.large])

end Coded
end Stability.Pulses.Word
