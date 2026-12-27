import Stability.Section01.Padding

/-! # Increasing the dimension of a Taylor program by one

The extra coordinate solves z' = -10z. Dropping its exponent gives the
old coefficient query when that exponent is zero. At positive exponents
only the new linear sink has a nonzero coefficient.
-/

noncomputable section
namespace Stability.FivePad

open Plane Pad Power Euler Scalar Numeric Rates
open Padding (expo vector sink)

variable {n : ℕ}

def field (F : Space n → Space n) (x : Space (n+1)) :=
  (Padding.split n).symm (Pad.field 1 F (Padding.split n x))

def drop (j : Multi (n+1)) : Multi n := (j.1,fun i => j.2 i.succ)

def coeff (A : Multi n → VectorCode n) (j : Multi (n+1)) :=
  if j.2 0 = 0 then vector (A (drop j))
  else if j = Power.unit 0 then sink n else Poly.zeroVec (n+1)

theorem drop_pr (n : ℕ) : Primrec (drop (n := n)) :=
  Primrec.fst.pair (tuple_pr fun i => Primrec.fin_app.comp .snd (.const i.succ))

theorem vector_pr (n : ℕ) : Primrec (vector (n := n)) := by
  refine Primrec.fst.pair (tuple_pr ?_)
  intro i
  cases i using Fin.cases with
  | zero => exact .const _
  | succ j =>
    change Primrec (fun v : VectorCode n => v.2 j)
    exact Primrec.fin_app.comp .snd (.const j)

theorem coeff_pr {A : ℕ → Multi n → VectorCode n} (h : Primrec₂ A) :
    Primrec₂ fun e => coeff (A e) :=
  Primrec.ite (Primrec.eq.comp (Primrec.fin_app.comp (Primrec.snd.comp .snd) (.const 0))
    (.const 0)) ((vector_pr n).comp (h.comp .fst ((drop_pr n).comp .snd)))
    (Primrec.ite (Primrec.eq.comp .snd (.const (Power.unit 0))) (.const _) (.const _))

@[simp] theorem drop_expo (k : Multi n) : drop (expo k) = k := by
  simp [drop,Padding.expo]

theorem expo_drop {j : Multi (n+1)} (h : j.2 0 = 0) : expo (drop j) = j := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i using Fin.cases <;> simp [Padding.expo,drop,h]

@[simp] theorem coeff_expo (A : Multi n → VectorCode n) (k : Multi n) :
    coeff A (expo k) = vector (A k) := by
  rw [coeff,drop_expo,ite_eq_left (by simp [Padding.expo])]

theorem read_coeff (A : Multi n → VectorCode n) (j : Multi (n+1)) :
    Padding.split n (Power.read (coeff A j)) =
      (if j.2 0 = 0 then Power.read (A (drop j)) else 0,
       fun _ => if j = Power.unit 0 then -10 else 0) := by
  by_cases h : j = Power.unit 0
  · subst j
    simp [coeff,Power.unit]
  by_cases h₀ : j.2 0 = 0
  · simp [coeff,h₀,h]
    rfl
  · simp [coeff,h₀,h]
    rfl

theorem represents {A : Multi n → VectorCode n} {F : Space n → Space n}
    (h : ∀ x, HasSum (fun k => monomial x k • Power.read (A k)) (F x))
    (x : Space (n+1)) :
    HasSum (fun j => monomial x j • Power.read (coeff A j)) (field F x) := by
  let f := fun j => Padding.split n (monomial x j • Power.read (coeff A j))
  have h₁ : HasSum (fun j => (f j).1) (F (Padding.split n x).1) := by
    apply (Padding.expo_inj.hasSum_iff _).mp
    · simpa [f,Function.comp_def] using h (Padding.split n x).1
    intro j hj
    have h₀ : j.2 0 ≠ 0 := fun he => hj ⟨_,expo_drop he⟩
    simp [f,read_coeff,h₀]
  have h₂ : HasSum (fun j => (f j).2) ((-10:ℝ) • (Padding.split n x).2) := by
    have he : (f (Power.unit 0)).2 = (-10:ℝ) • (Padding.split n x).2 := by
      funext i
      simp [f,read_coeff,unit_monomial]
      change x.2 0 * 10 = 10 * x.2 0
      ring
    rw [← he]
    exact hasSum_single (f := fun j => (f j).2) (Power.unit 0) (by
      intro j hj
      ext i
      simp [f,read_coeff,hj])
  have hs : HasSum f (Pad.field 1 F (Padding.split n x)) := h₁.prodMk h₂
  simpa only [Function.comp_def,f,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply,field] using
    hs.mapL (Padding.split n).symm.toContinuousLinearMap

theorem conjugate (F : Space n → Space n) (x : Space (n+1)) :
    Padding.split n (field F x) = Pad.field 1 F (Padding.split n x) := by
  rw [field,ContinuousLinearEquiv.apply_symm_apply]

theorem ls (F : Space n → Space n) : ODE.LS (field F) ↔ ODE.LS F :=
  (Cube.conjugate_ls (conjugate F)).trans (Pad.ls 1 F)

theorem las (F : Space n → Space n) : ODE.LAS (field F) ↔ ODE.LAS F :=
  (Cube.conjugate_las (conjugate F)).trans (Pad.las 1 F)

theorem gas (F : Space n → Space n) : ODE.GAS (field F) ↔ ODE.GAS F :=
  (Cube.conjugate_gas (conjugate F)).trans (Pad.gas 1 F)

theorem zero {F : Space n → Space n} (h : F 0 = 0) : field F 0 = 0 := by
  apply (Padding.split n).injective
  rw [conjugate,map_zero]
  exact Prod.ext h (by simp [Pad.field])

theorem complete {F : Space n → Space n}
    (h : ∀ x, ∃ γ, ODE.Solves F x γ) (x : Space (n+1)) : ∃ γ, ODE.Solves (field F) x γ := by
  obtain ⟨γ,hγ⟩ := h (Padding.split n x).1
  let η := fun t => (γ t,Pad.decay (Padding.split n x).2 t)
  have hs : ODE.Solves (Pad.field 1 F) (Padding.split n x) η := Pad.lift hγ _
  refine ⟨(Padding.split n).symm ∘ η,by simp [hs.1],fun t ht => ?_⟩
  simp only [Function.comp_apply,field,ContinuousLinearEquiv.apply_symm_apply]
  exact (Padding.split n).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hs.2 t ht)



theorem vector_norm (v : VectorCode n) :
    ‖Power.read (vector v)‖ ≤ ‖Power.read v‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  apply max_le (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  cases i using Fin.cases with
  | zero => simp [Power.read,Padding.vector]
  | succ j =>
    simpa [Power.read,Padding.vector] using norm_le_pi_norm (Power.read v).2 j

theorem drop_inj {a b : Multi (n+1)} (ha : a.2 0 = 0) (hb : b.2 0 = 0)
    (he : drop a = drop b) : a = b := by
  rw [← expo_drop ha,← expo_drop hb,he]

theorem tail {A : Multi n → VectorCode n} {R d N : ℕ}
    (h : AbsoluteTail (fun k => Power.read (A k)) R d N) :
    AbsoluteTail (fun j => Power.read (coeff A j)) R d (max 2 N) := by
  intro s hs
  let t := s.filter (fun j => j.2 0 = 0)
  have hg (j : Multi (n+1)) (hj : j.2 0 = 0) : degree (drop j) = degree j := by
    rw [← Padding.expo_degree,expo_drop hj]
  have ht : ∀ k ∈ t.image drop, N ≤ degree k := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hj,h₀⟩ := Finset.mem_filter.mp hj
    rw [hg _ h₀]
    exact (max_le_iff.mp (hs j hj)).2
  have hi : Set.InjOn drop (t : Set (Multi (n+1))) :=
    fun _ ha _ hb => drop_inj (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hb := h _ ht
  rw [Finset.sum_image hi] at hb
  apply le_trans _ hb
  unfold t
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro j hj
  by_cases h₀ : j.2 0 = 0
  · simp only [coeff,h₀,ite_true,hg _ h₀]
    exact mul_le_mul_of_nonneg_left (vector_norm _) (by positivity)
  · have hne : j ≠ Power.unit 0 := by
      intro he
      have hb := (max_le_iff.mp (hs j hj)).1
      rw [he,unit_degree] at hb
      omega
    simp [coeff,h₀,hne]

theorem agree {A B : Multi n → VectorCode n} {k : ℕ}
    (h : ∀ i, degree i ≤ k → Power.read (A i) = Power.read (B i))
    (j : Multi (n+1)) (hj : degree j ≤ k) :
    Power.read (coeff A j) = Power.read (coeff B j) := by
  apply (Padding.split n).injective
  rw [read_coeff,read_coeff]
  by_cases h₀ : j.2 0 = 0
  · rw [h _ (show degree (drop j) ≤ k by rw [← Padding.expo_degree,expo_drop h₀];exact hj)]
  · simp [h₀]

end Stability.FivePad

