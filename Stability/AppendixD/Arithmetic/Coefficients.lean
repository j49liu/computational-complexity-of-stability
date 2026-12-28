import Stability.AppendixD.Arithmetic.Spectrum
import Stability.Section03.LSCoding

/-! A primitive recursive printer for the coefficients. We group terms
with equal powers and equal phases, allowing cancellation. The support
bound does not depend on the input. -/
noncomputable section
namespace Stability.Isolation.Arithmetic
open Real Plane Euler Scalar Numeric Stability.Radial.Template

abbrev Mode := ℤ × Polynomial ℤ
abbrev GaussianCode := QCode × QCode

def Mode.wave (a : Mode) (T : ℝ) : ℂ :=
  (T:ℂ)^a.1 * Complex.exp (↑(2*π*a.2.eval₂ (Int.castRingHom ℝ) T) * Complex.I)

def gaussian (c : GaussianCode) : ℂ := (val c.1:ℂ) + (val c.2:ℂ)*Complex.I

def Term.mode (q : Term) : Mode := (q.power,q.phase)

def Term.coeff (q : Term) (e : ℕ) : ℂ :=
  ((q.re:ℂ) + (q.im:ℂ)*Complex.I) * (e:ℂ)^q.inputPower

theorem Term.print_coeff (q : Term) :
    ∃ c : ℕ → GaussianCode, Primrec c ∧ ∀ e, gaussian (c e) = q.coeff e := by
  obtain ⟨a,ha⟩ := Pulses.Word.Coding.rational q.re
  obtain ⟨b,hb⟩ := Pulses.Word.Coding.rational q.im
  let p := fun e => qpow (natQ e) q.inputPower
  have hp : Primrec p := qpow_pr.comp natQ_pr (.const _)
  refine ⟨fun e => (mulQ a (p e),mulQ b (p e)),
    (mulQ_pr.comp (.const a) hp).pair (mulQ_pr.comp (.const b) hp),?_⟩
  intro e
  simp [gaussian,p,ha,hb,coeff]
  ring

def support : List Term → Finset Mode
  | [] => ∅
  | q::l => insert q.mode (support l)

def grouped (k : Mode) (e : ℕ) : List Term → ℂ
  | [] => 0
  | q::l => (if q.mode = k then q.coeff e else 0) + grouped k e l

theorem grouped_printer (k : Mode) (l : List Term) :
    ∃ c : ℕ → GaussianCode, Primrec c ∧ ∀ e, gaussian (c e) = grouped k e l := by
  induction l with
  | nil => exact ⟨fun _ => (natQ 0,natQ 0),Primrec.const _,by simp [gaussian,grouped]⟩
  | cons q l ih =>
    obtain ⟨c,hc,he⟩ := ih
    by_cases h : q.mode = k
    · obtain ⟨b,hb,hb'⟩ := q.print_coeff
      refine ⟨fun e => (addQ (b e).1 (c e).1,addQ (b e).2 (c e).2),
        (addQ_pr.comp (Primrec.fst.comp hb) (Primrec.fst.comp hc)).pair
        (addQ_pr.comp (Primrec.snd.comp hb) (Primrec.snd.comp hc)),?_⟩
      intro e
      simp [grouped,h,← hb',← he,gaussian]
      ring
    exact ⟨c,hc,fun e => by simp [grouped,h,he]⟩

theorem waves (l : List Term) (Λ : Finset Mode) (hl : support l ⊆ Λ) (e : ℕ) (T : ℝ) :
    (l.map (fun q => q.eval e T)).sum = ∑ k ∈ Λ, grouped k e l * Mode.wave k T := by
  induction l with
  | nil => simp [grouped]
  | cons q l ih =>
    rw [support,Finset.insert_subset_iff] at hl
    simp only [List.map_cons,List.sum_cons,grouped,add_mul,Finset.sum_add_distrib,ih hl.2]
    congr 1
    rw [Finset.sum_eq_single_of_mem q.mode hl.1]
    · simp only [ite_true,Term.eval,Term.mode,Term.coeff,Mode.wave,mul_assoc]
    · intro k _ hk
      simp [Ne.symm hk]

theorem support_zero (l : List Term) (k : Mode) (hk : k ∈ support l) :
    k.2.eval 0 = 0 := by
  induction l with
  | nil => simp [support] at hk
  | cons q l ih =>
    rw [support,Finset.mem_insert] at hk
    rcases hk with rfl | h
    · exact q.zero
    · exact ih h

/-- All coefficients of the finite spectrum are primitive recursive in
the input, represented by pairs of rational codes. -/
theorem Spectral.coded {f : ℕ → ℝ → ℝ} (hf : Spectral f) :
    ∃ (Λ : Finset Mode) (c : Mode → ℕ → GaussianCode),
      (∀ k ∈ Λ, k.2.eval 0 = 0) ∧ (∀ k, Primrec (c k)) ∧
      ∀ e T, 0 < T → (f e T : ℂ) = ∑ k ∈ Λ, gaussian (c k e) * Mode.wave k T := by
  obtain ⟨l,hl⟩ := hf
  choose c hc he using fun k => grouped_printer k l
  refine ⟨support l,c,support_zero l,hc,fun e T ht => ?_⟩
  simp only [he,hl e T ht]
  exact waves l _ (Finset.Subset.refl _) e T

end Stability.Isolation.Arithmetic
