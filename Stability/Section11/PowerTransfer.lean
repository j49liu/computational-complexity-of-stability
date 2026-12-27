import Stability.Section11.PowerNearRoot

/-! A flat residual of a monic polynomial can be replaced by an exact zero
when the coefficient tests passed to quantifier elimination are clean. -/
noncomputable section
namespace Stability.PowerBound
open Filter Set Topology


variable {m : ℕ} {ρ : ℕ → QE.Env} {r s u : Rate}

theorem choose_eventually {α : Type} [Nonempty α] {p : ℕ → α → Prop}
    (h : ∀ᶠ i in along, ∃ x, p i x) : ∃ f : ℕ → α, ∀ᶠ i in along, p i (f i) := by
  classical
  have hs (i : ℕ) : ∃ x, (∃ y, p i y) → p i x := by
    by_cases hi : ∃ y, p i y
    · exact ⟨hi.choose,fun _ => hi.choose_spec⟩
    · exact ⟨Classical.arbitrary _,fun g => (hi g).elim⟩
  choose f hf using hs
  exact ⟨f,h.mono fun i hi => hf i hi⟩

theorem input_spec (m : ℕ) (ρ : ℕ → QE.Env) (s u : Rate) (i : ℕ) :
    QE.holds (input ρ s u i) (rootFormula m) ↔
      Nearby (monic (coeffs m (ρ i))) (s.val i) (u.val i) := by
  simp only [rootFormula_spec,input,insert,coeffs_update _ _ 0 (by decide),
    coeffs_update _ _ 1 (by decide),Function.update_of_ne (by decide : (1:ℕ) ≠ 0),
    Function.update_self]

theorem transfer (hs : Flat r s.val) (hu : Flat s u.val)
    (h : ∀ q ∈ tests (rootFormula m), Ready r (fun i => QE.read (ρ i) q)) :
    ∀ᶠ i in along, Nearby (monic (coeffs m (ρ i))) (s.val i) (u.val i) := by
  have ha : ∀ᶠ i in along, ∃ ε, 0 < ε ∧ ε ≤ u.val i ∧
      Nearby (monic (coeffs m (ρ i))) (s.val i) ε := by
    filter_upwards [s.pos,u.pos] with i hi hj
    exact tolerance (by unfold monic; fun_prop) hi hj
  obtain ⟨ε,he⟩ := choose_eventually ha
  have hf : Flat s ε := by
    apply hu.mono
    filter_upwards [he,u.pos] with i hi hj
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hi.1,abs_of_pos hj]
    exact hi.2.1
  let v : Rate := ⟨ε,he.mono fun _ hi => hi.1,hf.small⟩
  filter_upwards [compare hs hu (show Flat s v.val from hf) h,he] with i hi hj
  exact (input_spec m ρ s u i).mp (hi.mpr ((input_spec m ρ s v i).mpr hj.2.2))

theorem exact_root {t : ℕ → ℝ} (ht : ∀ᶠ i in along, |t i| < 1)
    (h : ∀ q ∈ tests (rootFormula m), Ready r (fun i => QE.read (ρ i) q))
    (hp : Flat r (fun i => monic (coeffs m (ρ i)) (t i))) :
    ∃ v : ℕ → ℝ, Flat r (fun i => v i - t i) ∧ ∀ᶠ i in along, monic (coeffs m (ρ i)) (v i) = 0 := by
  obtain ⟨s,hs,hp'⟩ := hp.intermediate
  obtain ⟨u,hu,hlt⟩ := hp'.enlarge
  have ha : ∀ᶠ i in along, ∃ y, |y-t i| < s.val i ∧ monic (coeffs m (ρ i)) y = 0 := by
    filter_upwards [transfer hs hu h,ht,hlt] with i hi hj hk
    exact hi _ hj (by rwa [Real.norm_eq_abs] at hk)
  obtain ⟨v,hv⟩ := choose_eventually ha
  refine ⟨v,hs.mono ?_,hv.mono fun _ hi => hi.2⟩
  filter_upwards [hv,s.pos] with i hi hj
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hj]
  exact hi.1.le


end Stability.PowerBound
