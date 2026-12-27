import Stability.AppendixC.SlitMult

/-! Finite sums of named functions and rational scaling. -/
noncomputable section
namespace Stability.Slit
open Plane Pad Power Scalar.Numeric Finset
variable {n : ℕ} {f g : ℕ → Space n → ℝ} {u v : Space n → ℝ}

theorem Named.add (hf : Named f) (hg : Named g) : Named (fun e x => f e x + g e x) := by
  obtain ⟨a,M,hc,hm,hs,hb⟩ := hf
  obtain ⟨b,N,hd,hn,ht,hg⟩ := hg
  refine ⟨fun e r => addQ (a e r) (b e r),fun R => M R+N R,
    (addQ_pr.to_comp.comp (hc.comp .fst .snd) (hd.comp .fst .snd)).to₂,
    Primrec.nat_add.to_comp.comp hm hn,fun e x => ?_,fun e R s => ?_⟩
  · simpa only [add_val,mul_add] using (hs e x).add (ht e x)
  rw [Nat.cast_add]
  refine le_trans ?_ (add_le_add (hb e R s) (hg e R s))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro r _
  rw [add_val,← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

theorem Named.neg (hf : Named f) : Named (fun e x => -f e x) := by
  obtain ⟨a,M,hc,hm,hs,hb⟩ := hf
  refine ⟨fun e r => negQ (a e r),M,(negQ_pr.to_comp.comp (hc.comp .fst .snd)).to₂,
    hm,fun e x => ?_,fun e R s => ?_⟩
  · simpa using (hs e x).neg
  simpa using hb e R s

theorem Named.sub (hf : Named f) (hg : Named g) : Named (fun e x => f e x - g e x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Named.one : Named (fun _ (_ : Space n) => (1:ℝ)) := by
  let a (r : Multi n) := if r = 0 then natQ 1 else natQ 0
  have ha : Primrec a := Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const _) (.const _)
  refine ⟨fun _ => a,fun _ => 1,(ha.comp .snd).to_comp.to₂,.const _,
    fun e x => ?_,fun e R s => ?_⟩
  · simpa [monomial,a] using
      (hasSum_single (f := fun r : Multi n => monomial x r * val (a r))
        0 (fun r hr => by simp [a,hr]))
  by_cases he : (0:Multi n) ∈ s
  · rw [sum_eq_single_of_mem _ he]
    · simp [degree,a]
    intro r _ hr
    simp [a,hr]
  rw [sum_eq_zero (fun k hk => by simp [a,show k ≠ 0 from fun h => he (h ▸ hk)])]
  simp

theorem Times.rat (r : ℚ) : Times (fun _ : Space n => (r:ℝ)) := by
  obtain ⟨p,hp⟩ := Interpolation.read_surjective (Finsupp.single 0 r)
  let q := Interpolation.readCode p 0
  have he : val q = (r:ℝ) := by simp [q,Interpolation.read_val,hp]
  obtain ⟨N,hN⟩ := exists_nat_gt |(r:ℝ)|
  rintro g ⟨a,M,hc,hm,hs,hb⟩
  refine ⟨fun e k => mulQ q (a e k),fun R => N*M R,
    (mulQ_pr.to_comp.comp (.const q) (hc.comp .fst .snd)).to₂,
    Primrec.nat_mul.to_comp.comp (.const _) hm,fun e x => ?_,fun e R s => ?_⟩
  · apply ((hs e x).mul_left (r:ℝ)).congr_fun
    intro k
    rw [mul_val,he]; ring
  simp only [mul_val,he,abs_mul,Nat.cast_mul]
  refine le_trans ?_ (mul_le_mul hN.le (hb e R s)
    (sum_nonneg fun _ _ => by positivity) (by positivity))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun k _ => by ring)

end Stability.Slit
