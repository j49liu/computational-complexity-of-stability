import Stability.AppendixB.Resonance
import Plane.Index
import Plane.Orbit
import Plane.CubeConjugacy

/-! # Reduction from finite sections to oscillator stability

For each label j in a section we use the unique first accepting time k.
The pair (j,k) determines one degree. The rational coefficient is coded
by its denominator, with zero representing absence. -/
noncomputable section
namespace Stability.Resonance
open Plane Scalar Rates Rates.Universal Scalar.Machine Encodable

theorem finite_lipschitz {a : ℕ → ℂ} (ha : (Function.support a).Finite) :
    LocallyLipschitz (field a) := by
  have he : field a = fun p : ℂ × ℂ =>
      (Complex.I * ↑(‖p.1‖^2) * p.1,
        Complex.I * p.2 + ∑ n ∈ ha.toFinset, a n * p.1^(n+1)) := by
    funext p
    unfold field
    congr 1
    rw [tsum_eq_sum (s := ha.toFinset) (by
      intro n hn
      have hz : a n = 0 := by simpa [Function.support] using hn
      rw [hz, zero_mul])]
  rw [he]
  apply ContDiff.locallyLipschitz (𝕂 := ℝ)
  apply ContDiff.prodMk
  · exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((contDiff_norm_sq ℝ).comp contDiff_fst))).mul contDiff_fst
  · fun_prop

/-- The ODE definition uses every solution on the positive half-line,
including curves that have no prescribed continuation to negative time. -/
theorem ode_ls (A : ℕ → Prop) [DecidablePred A] :
    ODE.LS (field (coefficients A)) ↔ {n | A n}.Finite := by
  constructor
  · intro h
    apply (stability A).mp
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := h ε hε
    exact ⟨δ,hδ,fun p hp hd => (hh (p 0) hp).2 p
      ⟨rfl,fun t _ => (hd t).hasDerivWithinAt⟩⟩
  · intro hf ε hε
    have hl := finite_lipschitz ((stable_iff _).mp ((stages A).mpr hf))
    obtain ⟨δ,hδ,hh⟩ := (stability A).mpr hf ε hε
    refine ⟨δ,hδ,?_⟩
    intro x hx
    obtain ⟨p,⟨hp,hd⟩,_⟩ := complete A x
    have hs : ODE.Solves (field (coefficients A)) x p :=
      ⟨hp,fun t _ => (hd t).hasDerivWithinAt⟩
    refine ⟨⟨p,hs⟩,?_⟩
    intro q hq t ht
    rw [hq.unique hs hl ht]
    exact hh p (hp.symm ▸ hx) hd t ht

def active (e n : ℕ) : Prop :=
  First (encodeInstance (program e) (encode (data e,n.unpair.1))) n.unpair.2

instance decideActive (e : ℕ) : DecidablePred (active e) := by
  intro n
  unfold active First
  infer_instance

theorem active_primrec : PrimrecRel active := by
  exact first_primrec.comp
    (encodeInstance_primrec₂.comp (program_primrec.comp .fst)
      (Primrec.encode.comp ((data_primrec.comp .fst).pair
        (Primrec.fst.comp (Primrec.unpair.comp .snd)))))
    (Primrec.snd.comp (Primrec.unpair.comp .snd))

theorem active_finite (e : ℕ) : {n | active e n}.Finite ↔ Index.FiniteSection e := by
  let label := fun n : ℕ => n.unpair.1
  have he : label '' {n | active e n} = {j | U e j} := by
    ext j
    constructor
    · rintro ⟨n,hn,rfl⟩
      exact (halts_iff_first _).mpr ⟨n.unpair.2,hn⟩
    · intro hj
      obtain ⟨k,hk⟩ := (halts_iff_first _).mp hj
      exact ⟨Nat.pair j k,by simpa [active] using hk,by simp [label]⟩
  unfold Index.FiniteSection
  rw [← he]
  refine ⟨fun h => h.image _,fun h => Set.Finite.of_finite_image h ?_⟩
  intro m hm n hn hmn
  change m.unpair.1 = n.unpair.1 at hmn
  change active e m at hm
  unfold active at hm
  rw [hmn] at hm
  have hk : m.unpair.2 = n.unpair.2 := first_unique hm hn
  simpa using congrArg (fun u : ℕ × ℕ => Nat.pair u.1 u.2) (show m.unpair = n.unpair from Prod.ext hmn hk)

def family (e : ℕ) := field (coefficients (active e))

theorem family_ls (e : ℕ) : ODE.LS (family e) ↔ Index.FiniteSection e :=
  (ode_ls _).trans (active_finite e)


theorem family_complete : Index.Complete SigmaTwo (fun e => ODE.LS (family e)) := by
  rw [show (fun e => ODE.LS (family e)) = Index.FiniteSection by
    exact funext fun e => propext (family_ls e)]
  exact Index.finite_complete

/-- The code 0 denotes zero, and a positive code d denotes 1/d. -/
def denominator (e n : ℕ) : ℕ := if active e n then 2^((n+1)^2) else 0

theorem denominator_primrec : Primrec₂ denominator := by
  have hp : Primrec₂ (fun x n : ℕ => x^n) :=
    Primrec₂.unpaired.mp (Primrec.nat_iff.mpr Nat.Primrec.pow)
  exact Primrec.ite active_primrec
    (hp.comp (.const 2) (hp.comp (Primrec.succ.comp .snd) (.const 2))) (.const 0)

theorem coefficient_exact (e n : ℕ) :
    coefficients (active e) n = (1 : ℂ) / ↑(denominator e n) := by
  by_cases h : active e n <;> simp [coefficients,denominator,h]

def decoded (d : ℕ → ℕ) := field (fun n => (1:ℂ)/↑(d n))

theorem decode_family (e : ℕ) : decoded (denominator e) = family e :=
  congrArg field (funext fun n => (coefficient_exact e n).symm)

/-- Uniform reduction with a computable stream of exact coefficients.
This statement does not assume a Taylor program compiler. -/
theorem stream_reduction {P : ℕ → Prop} (hP : SigmaTwo P) :
    ∃ d : ℕ → ℕ → ℕ, Computable₂ d ∧ ∀ i,
      (P i ↔ ODE.LS (decoded (d i))) ∧
      (∀ x, decoded (d i) x = 0 ↔ x = 0) ∧
      (∀ x, ∃! p : ℝ → ℂ × ℂ, p 0 = x ∧
        ∀ t, HasDerivAt p (decoded (d i) (p t)) t) := by
  obtain ⟨g,hg,h⟩ := family_complete.2 P hP
  refine ⟨fun i => denominator (g i),denominator_primrec.to_comp.comp
    (hg.comp Computable.fst) Computable.snd,?_⟩
  intro i
  rw [decode_family]
  exact ⟨h i,equilibrium _,complete (active (g i))⟩


/-- A uniform computable cutoff on complex polydisks. Index n is
the term of degree n+1. The bound holds for the absolute majorant,
hence also for the field after taking the two real components. -/
theorem absolute_tail (e R N : ℕ) (hN : 4*R ≤ N) :
    (∑' n : ℕ, ‖coefficients (active e) (n+N)‖ *
      (2*(R:ℝ))^(n+N+1)) ≤ (1/2:ℝ)^N := by
  have hmaj := majorant (active e) ((2*(R:ℝ) : ℝ) : ℂ)
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ (R:ℝ) by positivity),abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at hmaj
  have hs := (summable_nat_add_iff N).mpr hmaj
  have hg : Summable (fun n : ℕ => (1/2:ℝ)^(n+N+1)) := by
    simp only [pow_succ,pow_add]
    exact ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_right _).mul_right _
  refine (hs.tsum_le_tsum ?_ hg).trans ?_
  · intro n
    let m := n+N
    change ‖coefficients (active e) m‖ * (2*(R:ℝ))^(m+1) ≤ (1/2:ℝ)^(m+1)
    by_cases h : active e m
    · rw [coefficients,ite_eq_left h,norm_pow,norm_div,norm_one,Complex.norm_ofNat,
        sq (m+1),pow_mul,← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have hlt : 4*(R:ℝ) < 2^(m+1) := by
        have hnat : 4*R < 2^(m+1) := lt_of_le_of_lt
          (hN.trans (show N ≤ m+1 by unfold m; omega)) Nat.lt_two_pow_self
        exact_mod_cast hnat
      rw [div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity)]
      linarith
    · simp [coefficients,h]
  · simp only [pow_succ,pow_add,tsum_mul_right,
      tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
    apply le_of_eq
    ring

theorem cutoff_primrec : Primrec₂ (fun R k : ℕ => 4*R+k) :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) .fst) .snd

theorem effective_tail (e R k : ℕ) :
    (∑' n : ℕ, ‖coefficients (active e) (n+(4*R+k))‖ *
      (2*(R:ℝ))^(n+(4*R+k)+1)) ≤ (1/2:ℝ)^k :=
  (absolute_tail e R (4*R+k) (by omega)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))


/-- Separate the two rotations into the first and last pair of real coordinates. -/
def coordinates : (ℂ × ℂ) ≃L[ℝ] (Fin 4 → ℝ) :=
  (Plane.Escape.coords.prodCongr Plane.Escape.coords).trans
    (Plane.Euler.Cube.blocks 2).toContinuousLinearEquiv.symm

def realField (e : ℕ) (x : Fin 4 → ℝ) := coordinates (family e (coordinates.symm x))

theorem real_ls (e : ℕ) : ODE.LS (realField e) ↔ Index.FiniteSection e := by
  have he : ∀ x, coordinates (family e x) = realField e (coordinates x) := by
    intro x
    rw [realField,coordinates.symm_apply_apply]
  exact (Plane.Euler.Cube.conjugate_ls he).symm.trans (family_ls e)

theorem real_complete : Index.Complete SigmaTwo (fun e => ODE.LS (realField e)) := by
  rw [show (fun e => ODE.LS (realField e)) = Index.FiniteSection by
    exact funext fun e => propext (real_ls e)]
  exact Index.finite_complete

theorem real_equilibrium (e : ℕ) (x : Fin 4 → ℝ) : realField e x = 0 ↔ x = 0 := by
  simp [realField,family,equilibrium]

theorem real_global (e : ℕ) (x : Fin 4 → ℝ) :
    ∃ p : ℝ → (Fin 4 → ℝ), p 0 = x ∧ ∀ t, HasDerivAt p (realField e (p t)) t := by
  obtain ⟨p,⟨hp,hd⟩,_⟩ := complete (active e) (coordinates.symm x)
  refine ⟨coordinates ∘ p,by simp [hp],?_⟩
  intro t
  rw [realField,Function.comp_apply,coordinates.symm_apply_apply]
  exact coordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hd t)


/-- The same computable coefficient stream defines the real field and
supplies a majorant for every integer radius and requested precision. -/
theorem real_reduction {P : ℕ → Prop} (hP : SigmaTwo P) :
    ∃ g : ℕ → ℕ, Computable g ∧ Computable₂ (fun i => denominator (g i)) ∧
      ∀ i, (P i ↔ ODE.LS (realField (g i))) ∧
        (∀ x, realField (g i) x =
          coordinates (decoded (denominator (g i)) (coordinates.symm x))) ∧
        (∀ R k : ℕ, (∑' n : ℕ, ‖(1:ℂ)/↑(denominator (g i) (n+(4*R+k)))‖ *
          (2*(R:ℝ))^(n+(4*R+k)+1)) ≤ (1/2:ℝ)^k) := by
  obtain ⟨g,hg,h⟩ := real_complete.2 P hP
  refine ⟨g,hg,denominator_primrec.to_comp.comp (hg.comp Computable.fst) Computable.snd,
    fun i => ⟨h i,fun x => by rw [decode_family,realField],?_⟩⟩
  intro R k
  simpa only [coefficient_exact] using effective_tail (g i) R k

end Stability.Resonance
