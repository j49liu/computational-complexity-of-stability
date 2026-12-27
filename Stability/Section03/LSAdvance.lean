import Stability.Section03.CodedArcs
import Plane.OscMaximal

/-! An orbit cannot stall between successive sections at a positive radius.
On an incomplete turn the drift bound keeps it in a compact annulus. -/
noncomputable section
namespace Stability.Pulses.Word
open Plane Filter Topology Real Set Stability.Pulses.Lie Coordinate

theorem value_cont (Q : Formula) : Continuous fun p : Point => value p Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [value_rat]; exact continuous_const
  | add P Q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X P i hp => simp only [map_mul,value_coord]; exact hp.mul (continuous_apply _)

def ringSet (e : ℕ) (T : ℝ) : Set Point :=
  {p | p input = (e:ℝ) ∧ zSq p = T⁻¹ ∧ wSq p ∈ Icc (T⁻¹/2) 2}

theorem compact_ringSet (e : ℕ) {T : ℝ} (ht : 1 ≤ T) : IsCompact (ringSet e T) := by
  have hz : Continuous zSq := by unfold zSq; fun_prop
  have hw : Continuous wSq := by unfold wSq; fun_prop
  have hc : IsClosed (ringSet e T) :=
    (isClosed_eq (continuous_apply input) continuous_const).inter
      ((isClosed_eq hz continuous_const).inter (isClosed_Icc.preimage hw))
  have h : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  refine (isCompact_Icc (a := fun _ : Coordinate => -((e:ℝ)+2))
    (b := fun _ => (e:ℝ)+2)).of_isClosed_subset hc ?_
  rintro p ⟨he,hz,_,hw⟩
  have hsq (i : Coordinate) : -((e:ℝ)+2) ≤ p i ∧ p i ≤ (e:ℝ)+2 := by
    have hh : (0:ℝ) ≤ e := by positivity
    cases i
    · rw [he]; constructor <;> linarith
    all_goals
      unfold zSq at hz
      unfold wSq at hw
      constructor <;> nlinarith [sq_nonneg (p z₁),sq_nonneg (p z₂),sq_nonneg (p w₁),
        sq_nonneg (p w₂)]
  exact ⟨fun i => (hsq i).1,fun i => (hsq i).2⟩

theorem boost_ring (ℓ e : ℕ) : ∀ᶠ T : ℝ in atTop, ∀ p : Point,
    p input = (e:ℝ) → zSq p = T⁻¹ → 0 < wSq p → 0 < chi ℓ p := by
  filter_upwards [boost_lower ℓ,eventually_gt_atTop (0:ℝ)] with T hb ht
  intro p he hz hw
  obtain ⟨r,rfl,_⟩ := covers p e he (hz.symm ▸ inv_pos.mpr ht) hw
  have hr := r.time.symm.trans hz
  exact lt_of_lt_of_le (by norm_num) (hb r (inv_injective hr))

theorem ring_speed (e ℓ : ℕ) (Q : Formula) (hq : ∀ y : Chart, 0 < value y.pt Q) :
    ∀ᶠ T : ℝ in atTop, ∃ k : ℝ, 0 < k ∧ ∀ p ∈ ringSet e T, k ≤ value p Q * chi ℓ p := by
  filter_upwards [boost_ring ℓ e,eventually_ge_atTop (1:ℝ)] with T hb ht
  have hT := zero_lt_one.trans_le ht
  have hp (p : Point) (h : p ∈ ringSet e T) : 0 < value p Q * chi ℓ p := by
    obtain ⟨he,hz,hl,_⟩ := h
    have hw : 0 < wSq p := lt_of_lt_of_le (by positivity) hl
    obtain ⟨r,rfl,_⟩ := covers p e he (hz.symm ▸ inv_pos.mpr hT) hw
    exact mul_pos (hq r) (hb _ he hz hw)
  rcases (ringSet e T).eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  have hc : Continuous (chi ℓ) := by unfold chi; fun_prop
  obtain ⟨p,hm,hm'⟩ := (compact_ringSet e ht).exists_isMinOn h
    ((value_cont Q).mul hc).continuousOn
  exact ⟨_,hp p hm,fun _ h => hm' h⟩

theorem next_turn {θ v : ℝ → ℝ} {t k : ℝ}
    (h : ∀ s, t ≤ s → HasDerivAt θ (v s) s)
    (hk : 0 < k) (hv : ∀ s, t ≤ s → θ s ≤ θ t + c → k ≤ v s) :
    ∃ u, t < u ∧ θ u = θ t + c := by
  have hc : 0 < c := by unfold c; positivity
  have hi (u : ℝ) (hu : t < u) : ContinuousOn θ (Icc t u) :=
    fun s hs => (h s hs.1).continuousAt.continuousWithinAt
  by_contra! hbad
  have hm (s : ℝ) (hs : t ≤ s) : θ s < θ t + c := by
    rcases hs.eq_or_lt with rfl|hs
    · linarith
    by_contra! h'
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc hs.le (hi s hs) (show θ t + c ∈
      Icc (θ t) (θ s) from ⟨by linarith,h'⟩)
    exact hbad u (hu.1.lt_of_ne (by intro he'; rw [← he'] at he; linarith)) he
  let u := t + c/k
  have hu : t < u := lt_add_of_pos_right _ (by positivity)
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope θ v hu (hi u hu)
    (fun s hs => h s hs.1.le)
  have hh := hv s hs.1.le (hm s hs.1.le).le
  rw [he,le_div_iff₀ (sub_pos.mpr hu),show u - t = c/k by unfold u; ring,
    mul_div_cancel₀ _ hk.ne'] at hh
  linarith [hm u hu.le]

theorem drift_half (n : ℕ) : ∀ᶠ T : ℝ in atTop, drift n T ≤ T⁻¹/2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (2*((1+(n:ℝ))*c))]
    with T ht hl
  unfold drift
  field_simp
  linarith

theorem advance (e ℓ n : ℕ) (Q : Formula) (hq : ∀ y : Chart, 0 < value y.pt Q) :
    ∀ᶠ T : ℝ in atTop, ∀ θ : ℝ → ℝ, ∀ p : ℝ → Point,
      (∀ s, 0 ≤ s → p s input = (e:ℝ)) → (∀ s, 0 ≤ s → zSq (p s) = T⁻¹) →
      (∀ s, 0 ≤ s → HasDerivAt θ (value (p s) Q * chi ℓ (p s)) s) →
      ∀ t, 0 ≤ t → wSq (p t) ∈ Ico (T⁻¹) 1 →
      (∀ u, t ≤ u → θ u ≤ θ t + c → |wSq (p u) - wSq (p t)| ≤ drift n T) →
      ∃ u, t < u ∧ θ u = θ t + c := by
  filter_upwards [drift_half n,ring_speed e ℓ Q hq,eventually_ge_atTop (1:ℝ)]
    with T hd hv ht
  obtain ⟨k,hk,hk'⟩ := hv
  intro θ p he hz h t hs hr ha
  refine next_turn (fun u hu => h u (hs.trans hu)) hk ?_
  intro u hu hθ
  obtain ⟨hl,hh⟩ := abs_le.mp (ha u hu hθ)
  exact hk' _ ⟨he _ (hs.trans hu),hz _ (hs.trans hu),by linarith [hr.1],
    by linarith [hr.2,inv_le_one_of_one_le₀ ht]⟩

theorem live_convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (x : E) : Convex ℝ {t | LocalFlow.Live F x t} := by
  apply convex_iff_ordConnected.mpr
  constructor
  rintro s ⟨γ,hγ⟩ u ⟨η,hη⟩ t ⟨hs,hu⟩
  rcases le_total 0 t with h|h
  · exact ⟨η,hη.restrict (mem_uIcc.mpr (.inl ⟨h,hu⟩))⟩
  exact ⟨γ,hγ.restrict (mem_uIcc.mpr (.inr ⟨hs,h⟩))⟩

end Stability.Pulses.Word
