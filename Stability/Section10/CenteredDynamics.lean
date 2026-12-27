import Stability.Section10.MomentBounds

/-! # Conjugacy of the finite moment equation and the centered system -/
noncomputable section
namespace Stability.Moments
open Plane Set

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}

def rate (m : Higher ι D) : ℝ := m.val.val.index.card

def diagonal (L : State ι D → ι → ℝ) (z : Space ι D) : Space ι D :=
  (L (unpack z),fun m => -rate m * z.2 m)

omit [Fintype ι] [DecidableEq ι] in
theorem rate_ge (m : Higher ι D) : 2 ≤ rate m := by
  unfold rate
  exact_mod_cast m.property

variable {L : State ι D → ι → ℝ} {Y₀ : State ι D} {Y : ℝ → State ι D}
    {z₀ : Space ι D} {z : ℝ → Space ι D}

theorem pack_solves (hd : 1 ≤ D) (h : ODE.Solves (field L) Y₀ Y) :
    ODE.Solves (diagonal L) (pack Y₀) (pack ∘ Y) := by
  refine ⟨congrArg pack h.1,?_⟩
  intro t ht
  have hh := lifted hd h
  have ha : HasDerivWithinAt (fun s => base (Y s)) (L (Y t)) (Ici 0) t :=
    hasDerivWithinAt_pi.mpr (fun i => hh.first i t ht)
  have hb : HasDerivWithinAt (fun s => (pack (Y s)).2)
      (fun m => -rate m * (pack (Y t)).2 m) (Ici 0) t := by
    apply hasDerivWithinAt_pi.mpr
    intro m
    have hm : m.val.val.index.toList.length ≤ D := by
      rw [Multiset.length_toList]
      exact m.val.val.bound
    have he := hh.centered_deriv _ hm ht
    rw [Multiset.length_toList] at he
    exact he
  change HasDerivWithinAt (pack ∘ Y) (diagonal L (pack (Y t))) (Ici 0) t
  rw [diagonal,unpack_pack]
  exact ha.prodMk hb

omit [Fintype ι] [DecidableEq ι] in
theorem rhs_congr (u : ι → ℝ) {A B : Data ι} (he : ∀ w : List ι, w.length ≤ D → A w = B w)
    (w : List ι) (hw : w.length ≤ D) : rhs u A w = rhs u B w := by
  induction w generalizing A B D with
  | nil => simp [rhs]
  | cons i w ih =>
    have h₁ (v : List ι) (hv : v.length ≤ w.length) : front A i v = front B i v :=
      he (i::v) (by simp at hw ⊢; omega)
    rw [rhs,rhs,ih h₁ le_rfl,he w (by simp at hw; omega),he _ hw]

theorem datum_derivative (h : ODE.Solves (diagonal L) z₀ z) {t : ℝ} (ht : 0 ≤ t)
    (w : List ι) (hw : w.length ≤ D) :
    HasDerivWithinAt (fun s => datum (z s).2 w) (rhs 0 (datum (z t).2) w) (Ici 0) t := by
  rw [rhs_zero]
  cases w with
  | nil => simpa [datum_nil] using hasDerivWithinAt_const t (Ici 0) (1:ℝ)
  | cons i w =>
    cases w with
    | nil => simpa [datum_first] using hasDerivWithinAt_const t (Ici 0) (0:ℝ)
    | cons j w =>
      let m : Higher ι D := ⟨coord ((i::j::w : List ι) : Multiset ι) hw
        (Multiset.card_pos.mp (show 0 < (i::j::w).length by simp)),
        show 2 ≤ (i::j::w).length by simp⟩
      have he (s) : datum (z s).2 (i::j::w) = (z s).2 m := by
        change 0 + tailData (z s).2 m.val.val.index = _
        simp [tailData,m.property,m.val.val.bound,coord]
      simp only [he]
      exact hasDerivWithinAt_pi.mp (h.2 t ht).snd m

theorem unpack_solves (hd : 1 ≤ D) (h : ODE.Solves (diagonal L) z₀ z) :
    ODE.Solves (field L) (unpack z₀) (unpack ∘ z) := by
  refine ⟨congrArg unpack h.1,?_⟩
  intro t ht
  apply hasDerivWithinAt_pi.mpr
  intro m
  have hw : m.val.index.toList.length ≤ D := by rw [Multiset.length_toList]; exact m.val.bound
  have hb : ∀ i, HasDerivWithinAt (fun s => (z s).1 i) (L (unpack (z t)) i) (Ici 0) t :=
    fun i => hasDerivWithinAt_pi.mp (h.2 t ht).fst i
  have he := shift_deriv (Y := fun s => datum (z s).2) (z := fun s => (z s).1)
    (u := 0) (t := t) m.val.index.toList 0 hb
    (fun v hv => by simpa using datum_derivative h ht v (hv.trans hw))
  rw [zero_add,shift_null,add_zero,
    ← rhs_congr _ (expand_unpack (z t)) _ hw,expand,grouped,words,Multiset.coe_toList] at he
  change HasDerivWithinAt _ (momentRhs (L (unpack (z t)) + base (unpack (z t)))
    (extend (unpack (z t))) m.val.index) _ _
  rw [base_unpack hd]
  exact he

theorem solves_iff (hd : 1 ≤ D) : ODE.Solves (field L) Y₀ Y ↔
    ODE.Solves (diagonal L) (pack Y₀) (pack ∘ Y) := by
  refine ⟨pack_solves hd,fun h => ?_⟩
  simpa [Function.comp_def,unpack_pack] using unpack_solves hd h

omit [Fintype ι] [DecidableEq ι] in
theorem unpack_zero_error (x : ι → ℝ) :
    unpack (x,(0 : Higher ι D → ℝ)) = graph D x := by
  have he : datum (0 : Higher ι D → ℝ) = origin := by
    funext w
    rw [datum,Pi.add_apply,words]
    unfold tailData
    split_ifs <;> simp
  funext m
  simp only [unpack,graph,he,zero_center,monomial,Multiset.prod_map_toList]

namespace Polynomial

def original (f : ι → Poly ι) (x : ι → ℝ) := fun i => read x (f i)

omit [Fintype ι] in
theorem centered {f : ι → Poly ι} (hf : ∀ i, (f i).totalDegree ≤ D) :
    Tracking.Centered (original f) (diagonal (D := D) (value f)) rate := by
  refine ⟨fun x => ?_,fun _ _ => rfl,fun m => lt_of_lt_of_le (by norm_num) (rate_ge m)⟩
  apply Prod.ext
  · funext i
    simp only [diagonal,unpack_zero_error,value,original,graph_value x (hf i)]
  funext m
  simp [diagonal]

end Polynomial
end Stability.Moments
