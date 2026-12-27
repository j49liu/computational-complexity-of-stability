import Stability.Section11.PowerLipschitz

/-! Use a single sum of squares to correct all flat entries in a finite
family. A locally Lipschitz perturbation cannot turn a nonflat entry flat. -/
noncomputable section
namespace Stability.PowerBound
open Filter Set Topology


variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : ℕ → E} {r : Rate}

theorem flat_sum (s : Finset I) (g : I → ℕ → ℝ) (h : ∀ j ∈ s, Flat r (g j)) :
    Flat r (fun i => ∑ j ∈ s, g j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Flat.zero r ℝ
  | @insert j l hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem repair_tests (H : Repair E) (hx : Tendsto x along (𝓝 0)) (r : Rate)
    (s : List I) (g : I → E → ℝ) (hg : ∀ j, AnalyticAt ℝ (g j) 0) :
    ∃ y : ℕ → E, Flat r (fun i => y i - x i) ∧
      ∀ j ∈ s, Ready r (fun i => g j (y i)) := by
  classical
  let l := s.toFinset.filter fun j => Flat r (fun i => g j (x i))
  let f : E → ℝ := fun z => ∑ j ∈ l, g j z ^ 2
  have ha : AnalyticAt ℝ f 0 :=
    Finset.analyticAt_fun_sum (f := fun j z => g j z ^ 2) _ fun j _ => (hg j).fun_pow _
  have he : Flat r (fun i => f (x i)) := by
    apply flat_sum l (fun j i => g j (x i) ^ 2)
    intro j hj
    have hj' : Flat r (fun i => g j (x i)) := (Finset.mem_filter.mp hj).2
    simpa only [sq] using hj'.times hj'.small
  obtain ⟨y,hy,hz⟩ := H f ha r x hx he
  have hlim := hy.near hx
  refine ⟨y,hy,fun j hj => ⟨⟨g j 0,(hg j).continuousAt.tendsto.comp hlim⟩,fun hj' => ?_⟩⟩
  have hy' : Flat r (fun i => x i - y i) := by
    apply hy.mono
    exact Eventually.of_forall fun i => (norm_sub_rev _ _).le
  have hm : j ∈ l := Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr hj,hy'.transport hlim (hg j) hj'⟩
  filter_upwards [hz] with i hi
  unfold f at hi
  have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (g k (y i)))).mp hi j hm
  exact sq_eq_zero_iff.mp hsq


end Stability.PowerBound
