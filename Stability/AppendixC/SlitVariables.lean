import Stability.AppendixC.SlitAlgebra

/-! Monomial multiplication is a translation on multi-indices. The
finite mass estimate only needs the preimage of a finite set. -/
noncomputable section
namespace Stability.Slit
open Plane Pad Power Scalar.Numeric Finset
variable {n : ℕ} {f g : ℕ → Space n → ℝ} {u v : Space n → ℝ}

theorem shift_pr (b : Multi n) : Primrec (fun k => b + k) :=
  ((Primrec.nat_add.comp (.const b.1.1) (Primrec.fst.comp .fst)).pair
    (Primrec.nat_add.comp (.const b.1.2) (Primrec.snd.comp .fst))).pair
    (tuple_pr fun i => Primrec.nat_add.comp (.const (b.2 i)) (Primrec.fin_app.comp .snd (.const i)))

theorem lower_pr (b : Multi n) : Primrec (fun k => k - b) :=
  ((Primrec.nat_sub.comp (Primrec.fst.comp .fst) (.const b.1.1)).pair
    (Primrec.nat_sub.comp (Primrec.snd.comp .fst) (.const b.1.2))).pair
    (tuple_pr fun i => Primrec.nat_sub.comp (Primrec.fin_app.comp .snd (.const i)) (.const (b.2 i)))

def shifted (b : Multi n) (a : ℕ → Multi n → QCode) (e : ℕ) (k : Multi n) : QCode :=
  if b+(k-b) = k then a e (k-b) else natQ 0

set_option maxHeartbeats 900000 in
theorem shifted_comp (b : Multi n) {a : ℕ → Multi n → QCode} (ha : Computable₂ a) :
    Computable₂ (shifted b a) := by
  have hl := (lower_pr b).comp (Primrec.snd (α := ℕ) (β := Multi n))
  have ht := (Primrec.eq.comp ((shift_pr b).comp hl) .snd).computablePred
  change Computable (fun z : ℕ × Multi n => shifted b a z.1 z.2)
  apply (ht.decide.cond (ha.comp .fst hl.to_comp) (.const (natQ 0))).of_eq
  intro x
  simp only [Bool.cond_decide,shifted]

theorem shifted_eq (b : Multi n) (a : ℕ → Multi n → QCode) (e : ℕ) (r : Multi n) :
    shifted b a e (b+r) = a e r := by simp [shifted]

theorem shift_monomial (x : Space n) (b r : Multi n) :
    monomial x (b+r) = monomial x b * monomial x r := by
  simp [Power.monomial,pow_add,prod_mul_distrib]
  ring

theorem shift_degree (b r : Multi n) : degree (b+r) = degree b + degree r := by
  simp [degree,sum_add_distrib]
  omega

theorem Times.mono (b : Multi n) : Times (fun x : Space n => monomial x b) := by
  rintro g ⟨a,M,hc,hm,hs,hb⟩
  have hi : Function.Injective (fun r : Multi n => b+r) := fun _ _ h => add_left_cancel h
  refine ⟨shifted b a,fun R => R^degree b * M R,shifted_comp b hc,
    Primrec.nat_mul.to_comp.comp (Five.Program.power_pr.comp .id (.const _)).to_comp hm,
    fun e x => ?_,fun e R s => ?_⟩
  · apply (hi.hasSum_iff _).mp
    · apply ((hs e x).mul_left (monomial x b)).congr_fun
      intro r
      simp [shifted_eq,shift_monomial,mul_assoc]
    intro k hk
    have h : b+(k-b) ≠ k := fun h => hk ⟨k-b,h⟩
    simp [shifted,h]
  let t := s.filter (fun k => b+(k-b) = k)
  let u := t.image (fun k => k-b)
  have he : t = u.image (fun r => b+r) := by
    ext k
    constructor
    · intro hk
      exact mem_image.mpr ⟨k-b,mem_image.mpr ⟨k,hk,rfl⟩,(mem_filter.mp hk).2⟩
    intro hk
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hk
    obtain ⟨k',hk',rfl⟩ := mem_image.mp hr
    have hh : b + (k'-b) = k' := (mem_filter.mp hk').2
    rw [hh]
    exact hk'
  rw [← sum_subset (show t ⊆ s from filter_subset _ _) (fun k hk hkt => by
    have h : b+(k-b) ≠ k := fun h => hkt (mem_filter.mpr ⟨hk,h⟩)
    simp [shifted,h]),he,sum_image hi.injOn,Nat.cast_mul,Nat.cast_pow]
  simp only [shift_degree,pow_add,shifted_eq,mul_assoc,← mul_sum]
  exact mul_le_mul_of_nonneg_left (hb e R u) (by positivity)

theorem Times.fst (i : Fin 2) : Times (fun x : Space n => x.1 i) := by
  intro g hg
  fin_cases i
  · simpa [monomial] using (Times.mono (n := n) ((1,0),0)) hg
  simpa [monomial] using (Times.mono (n := n) ((0,1),0)) hg

theorem Times.snd (i : Fin n) : Times (fun x : Space n => x.2 i) := by
  intro g hg
  simpa only [unit_monomial] using (Times.mono (Power.unit i)) hg

end Stability.Slit
