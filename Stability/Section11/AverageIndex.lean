import Stability.Section11.AverageCertificate

/-! # Searching finite Taylor prefixes at the nonexpansive endpoint

An index for the finite real-algebraic test suffices for the search.
Necessity uses the two analytic hypotheses of `certificate_iff`. -/
noncomputable section
namespace Stability.Average
open Plane Pad Power Euler Scalar.Numeric
variable {n e : ℕ} {F : Space n → Space n} {A : Multi n → Space n}

def table (n : ℕ) (w : ℕ × List ℕ) (x : Space n) :=
  ∑ j ∈ Finset.range (cut n (2*(w.1+1)+1)),
    monomial x (enumerate n j) • Power.read (use n w.2 j)

def FiniteTest (n : ℕ) (w : ℕ × List ℕ) := Test (table n w) (2*(w.1+1))

def agrees (n e : ℕ) (w : ℕ × List ℕ) :=
  ∀ j < cut n (2*(w.1+1)+1), (decoder n).coeff e (enumerate n j) (use n w.2 j)

def search (n e : ℕ) := ∃ w : ℕ × List ℕ, agrees n e w ∧ FiniteTest n w

private theorem agrees_aux {α : Type} [Primcodable α] (p : Program n)
    {e m : α → ℕ} {l : α → List ℕ} (he : Primrec e) (hm : Primrec m) (hl : Primrec l) :
    REPred (fun z => ∀ j < cut n (m z),
      p.coeff (e z) (enumerate n j) (use n (l z) j)) := by
  apply enum_all ((cut_pr n).comp hm)
  have hk := (enumerate_pr n).comp (Primrec.snd (α := α))
  have hv := use_pr n (hl.comp .fst) .snd
  have hh := pre p.coeff_re ((he.comp .fst).pair (hk.pair hv))
  exact hh

theorem search_re (n : ℕ) (ht : REPred (FiniteTest n)) : REPred (search n) := by
  unfold search
  apply enum_exists
  have hu := Primrec.snd (α := ℕ) (β := ℕ × List ℕ)
  have hm := Primrec.succ.comp (Primrec.nat_mul.comp (.const 2)
    (Primrec.succ.comp (Primrec.fst.comp hu)))
  have ha := agrees_aux (decoder n) (Primrec.fst (α := ℕ)) hm (Primrec.snd.comp hu)
  exact both ha (pre ht hu)

theorem prefix_eq (h : ExactName (decoder n) e A F) {w : ℕ × List ℕ} (ha : agrees n e w) :
    table n w = truncated A (2*(w.1+1)) := by
  funext x
  apply Finset.sum_congr rfl
  intro j hj
  rw [Power.term,h.exactCoeff _ _ (ha j (Finset.mem_range.mp hj))]

theorem exists_table (h : ExactName (decoder n) e A F) (k : ℕ) :
    ∃ l, agrees n e (k,l) := by
  have hv (j : ℕ) : ∃ v, (decoder n).coeff e (enumerate n j) (stored n v) := by
    obtain ⟨v,hv⟩ := h.get (enumerate n j)
    obtain ⟨u,hu⟩ := store v
    exact ⟨u,hu.symm ▸ hv⟩
  choose f hf using hv
  refine ⟨(List.range (cut n (2*(k+1)+1))).map f, fun j hj => ?_⟩
  simpa only [use,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj,
    Option.map_some,Option.getD_some] using hf j

theorem search_iff (h : ExactName (decoder n) e A F) : search n e ↔ Certificate A := by
  constructor
  · rintro ⟨w,ha,ht⟩
    exact ⟨w.1,by rw [← prefix_eq h ha]; exact ht⟩
  rintro ⟨k,hk⟩
  obtain ⟨l,ha⟩ := exists_table h k
  refine ⟨(k,l),ha,?_⟩
  unfold FiniteTest
  rwa [prefix_eq h ha]

theorem search_sound (h : Accepts e F) (ha : Nonexpansion.Admissible F) (hs : search n e) :
    ODE.LAS F := by
  obtain ⟨A,hA⟩ := h.2
  exact sound hA ha ((search_iff hA).mp hs)

theorem complete_of_test (hl : IsolatedPower n)
    (hd : ∀ i F, Accepts (n := n) i F → Nonexpansion.Admissible F → AnalyticData F)
    (ht : REPred (FiniteTest n)) :
    CompleteOn REPred (Nonexpansion.Valid n) (Nonexpansion.Local n) := by
  refine ⟨⟨search n,search_re n ht,?_⟩,Nonexpansion.hard n⟩
  rintro i ⟨F,hF,ha⟩
  obtain ⟨A,hA⟩ := hF.2
  exact (search_iff hA).trans ((certificate_iff hl (hd i F hF ha) hA ha).trans
    (Taylor.holds_iff hF ODE.LAS).symm)


/-- The certificate can be written using just a finite tuple of real
multilinear forms. Extension by zero lets us evaluate the two finite
sums with the usual series API. -/
abbrev Forms (n m : ℕ) := ∀ i : Fin (m+1), Space n [×i.val]→L[ℝ] ℝ

def extend {m : ℕ} (p : Forms n m) : FormalMultilinearSeries ℝ (Space n) ℝ :=
  fun i => if h : i < m+1 then p ⟨i,h⟩ else 0

def Inequalities (G : Space n → Space n) (m : ℕ) :=
  ∃ p : Forms n m, (extend p).partialSum (m+1) 0 = 0 ∧
    ∃ a r : ℝ, 0 < a ∧ 0 < r ∧ ∀ x, ‖x‖ < r →
      a * ‖x‖^m ≤ (extend p).partialSum (m+1) x ∧
      a * ‖x‖^m ≤ -((extend p).derivSeries.partialSum m x (G x))

theorem test_iff_inequalities (G : Space n → Space n) (m : ℕ) :
    Test G m ↔ Inequalities G m := by
  have hgrad (p : Forms n m) (x : Space n) :
      slope ((extend p).partialSum (m+1)) G x =
        (extend p).derivSeries.partialSum m x (G x) := by
    have h := (cutoff_series (extend p) (m+1)).fderiv'
    have he : cutoff (extend p) (m+1) = extend p := by
      funext i
      by_cases hi : i < m+1 <;> simp [cutoff,extend,hi]
    rw [he] at h
    have hv := h.eq_partialSum' x (by simp) m (by omega)
    rw [sub_zero] at hv
    rw [slope,hv]
  constructor
  · rintro ⟨p,hp,a,ha,hb⟩
    let q : Forms n m := fun i => p i.val
    have he : (extend q).partialSum (m+1) = p.partialSum (m+1) := by
      funext x
      apply Finset.sum_congr rfl
      intro i hi
      simp [extend,q,Finset.mem_range.mp hi]
    rw [← he] at hp hb
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hb
    refine ⟨q,hp,a,r,ha,hr,fun x hx => ?_⟩
    rw [← hgrad]
    exact h (mem_ball_zero_iff.mpr hx)
  rintro ⟨p,hp,a,r,ha,hr,h⟩
  refine ⟨extend p,hp,a,ha,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : Space n) hr] with x hx
  rw [hgrad]
  exact h x (mem_ball_zero_iff.mp hx)

theorem complete_of_inequalities (hl : IsolatedPower n)
    (hd : ∀ i F, Accepts (n := n) i F → Nonexpansion.Admissible F → AnalyticData F)
    (ht : REPred (fun w => Inequalities (table n w) (2*(w.1+1)))) :
    CompleteOn REPred (Nonexpansion.Valid n) (Nonexpansion.Local n) := by
  apply complete_of_test hl hd
  unfold FiniteTest
  simpa only [test_iff_inequalities] using ht

end Stability.Average
