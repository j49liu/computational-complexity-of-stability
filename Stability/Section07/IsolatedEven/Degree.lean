import Stability.Section07.IsolatedEven.Count

/-!
# Homotopy invariance of parity and outward rays

A homotopy avoiding zero has a uniform positive lower bound on its norm.
On a fine enough subdivision and two nearby time slices, the maximum
coordinate labels can never include both signs of an index in one prism.
The prism identity then preserves the count along the homotopy.
-/

namespace Stability.EvenLS
noncomputable section
open Set Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem score_add (I : List ι) (n : ℕ) (f g : Co (Vec ι)) :
    score I n (f+g) = score I n f + score I n g := by
  unfold score
  rw [refine_add]
  exact oct_add I _ _

theorem score_bd (I : List ι) (n : ℕ) (f : Co (Vec ι)) :
    score I n (bd f) = 0 := by
  unfold score
  rw [refine_bd,pull_bd,oct_bd]

theorem score_step {I : List ι} (hI : I.Nodup) (hu : ∀ i, i ∈ I) {n : ℕ} {q : ℝ}
    (h0 : 0 ≤ q) (h1 : q ≤ 1) (hq : (1-q)*I.length ≤ 1)
    {a b : Vec ι → Label ι}
    (h : ∀ x ∈ shell ι, ∀ y ∈ shell ι, dist x y ≤ q^n * 2 →
      ∀ v : Label ι, (v = a x ∨ v = b x) → flip v ≠ a y ∧ flip v ≠ b y) :
    score I n (pull a (hit (target I))) = score I n (pull b (hit (target I))) := by
  rw [← CharTwo.add_eq_zero, ← score_add, ← prism_identity, score_add, score_bd, zero_add]
  unfold score
  rw [← oct_zero I]
  apply oct_congr
  intro l hl
  have hnd : (l.map Prod.fst).Nodup := hl.symm ▸ hI
  have hx : ∀ x ∈ l.map vertex, x ∈ cell l := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact vertex_mem hv
  have hq' : (1-q)*↑(l.map vertex).length ≤ 1 := by
    simpa only [←hl,List.length_map] using hq
  suffices refineCo avg n (prism a b (bd (hit (target I)))) (l.map vertex) =
      refineCo avg n 0 (l.map vertex) by
    rw [refine_zero] at this
    exact this
  apply refine_congr n (cell_convex hnd) hx (vertex_mesh l) (by norm_num) h0 h1 hq'
  intro m hms hmd
  apply prism_zero
  intro w hw
  apply bd_target hu
  intro v hv hneg
  obtain ⟨x,hx',hxv⟩ := hw _ hv
  obtain ⟨y,hy',hyv⟩ := hw _ hneg
  have he := h x (hms _ hx').1 y (hms _ hy').1 (hmd x hx' y hy') v hxv
  exact hyv.elim he.1 he.2

theorem interval_step {P : ℝ → Bit} {δ : ℝ} (hd : 0 < δ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, dist t u < δ → P t = P u) :
    P 0 = P 1 := by
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hd
  let t (i : ℕ) := (i:ℝ) / (m+1)
  have hmem (i : ℕ) (hi : i ≤ m+1) : t i ∈ Icc (0:ℝ) 1 := by
    refine ⟨by unfold t; positivity, (div_le_one (by positivity)).mpr ?_⟩
    norm_cast
  have hstep (i : ℕ) (hi : i ≤ m+1) : P 0 = P (t i) := by
    induction i with
    | zero => simp [t]
    | succ i ih =>
      exact (ih (by omega)).trans (h _ (hmem _ (by omega : i ≤ m+1)) _ (hmem _ hi) (by
        rw [dist_comm,Real.dist_eq,show t (i+1) - t i = (1:ℝ)/(m+1) by
          unfold t; push_cast; ring, abs_of_pos (by positivity)]
        exact hm))
  have ht : t (m+1) = 1 := by
    unfold t
    push_cast
    exact div_self (by positivity)
  simpa only [ht] using hstep (m+1) le_rfl

variable [Nonempty ι]

omit [DecidableEq ι] in
theorem no_even_homotopy (H : ℝ × Vec ι → Vec ι) (hc : Continuous H)
    (hzero : ∀ (x : Vec ι), H (0,x) = x)
    (hone : ∀ (x : Vec ι), H (1,-x) = H (1,x))
    (h : ∀ p ∈ (Icc (0:ℝ) 1 ×ˢ shell ι), H p ≠ 0) : False := by
  classical
  let I := (Finset.univ : Finset ι).toList
  have hi : I.Nodup := Finset.nodup_toList _
  have hu : ∀ i, i ∈ I := fun i => Finset.mem_toList.mpr (mem_univ i)
  have hne : I ≠ [] := by
    intro he
    simpa [he] using hu (Classical.arbitrary ι)
  have hcpt : IsCompact (Icc (0:ℝ) 1 ×ˢ shell ι) := isCompact_Icc.prod shell_compact
  obtain ⟨ε,hε,hlo⟩ := hcpt.exists_forall_le' hc.norm.continuousOn
    (fun p hp => norm_pos_iff.mpr (h p hp))
  obtain ⟨δ,hδ,hsmall⟩ := Metric.uniformContinuousOn_iff.mp
    (hcpt.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
  let q := 1 - 1 / ((I.length:ℝ)+1)
  have hq0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by simp))
  have hq1 : q < 1 := sub_lt_self _ (by positivity)
  have hq : (1-q)*I.length ≤ 1 := by
    unfold q
    rw [sub_sub_cancel,one_div,inv_mul_le_iff₀ (by positivity)]
    simp
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (half_pos hδ) hq1
  let lab (t : ℝ) (x : Vec ι) := tag (H (t,x))
  let P (t : ℝ) := score I n (pull (lab t) (hit (target I)))
  have hstep : P 0 = P 1 := by
    refine interval_step hδ fun t ht u hU htu => ?_
    refine score_step hi hu hq0 hq1.le hq ?_
    intro x hx y hy hd v hv
    have hd' : dist x y < δ := hd.trans_lt (by linarith)
    have hs (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1)
        (hab : dist a b < δ) : flip (lab a x) ≠ lab b y := by
      have hp : (a,x) ∈ Icc (0:ℝ) 1 ×ˢ shell ι := ⟨ha,hx⟩
      have hp' : (b,y) ∈ Icc (0:ℝ) 1 ×ˢ shell ι := ⟨hb,hy⟩
      exact tag_ne_flip ((hsmall _ hp _ hp' (by rw [Prod.dist_eq]; exact max_lt hab hd')).trans_le
        (hlo _ hp))
    rcases hv with rfl|rfl
    · exact ⟨hs t ht t ht (by simpa),hs t ht u hU htu⟩
    · exact ⟨hs u hU t ht (by rwa [dist_comm]),hs u hU u hU (by simpa)⟩
  have hstart : lab 0 = tag := funext fun x => congrArg tag (hzero x)
  have hfinish : ∀ x, lab 1 (-x) = lab 1 x := fun x => congrArg tag (hone x)
  unfold P at hstep
  rw [hstart,score_identity hi,score_even hne n hfinish] at hstep
  exact one_ne_zero hstep

omit [DecidableEq ι] in
theorem outward (F : Vec ι → Vec ι) (hc : Continuous F)
    (he : ∀ x, F (-x) = F x) (hz : ∀ x, F x = 0 → x = 0) :
    ∃ x : Vec ι, x ≠ 0 ∧ ∃ a : ℝ, 0 < a ∧ F x = a • x := by
  by_contra! hn
  apply no_even_homotopy (fun p : ℝ × Vec ι => (1-p.1) • p.2 - p.1 • F p.2)
    (by fun_prop) (fun x => by simp) (fun x => by simp [he])
  rintro ⟨t,x⟩ ⟨⟨ht,ht'⟩,hx⟩ hfx
  change 0 ≤ t at ht
  change t ≤ 1 at ht'
  change (1-t) • x - t • F x = 0 at hfx
  have hx' := shell_ne hx
  rcases ht.eq_or_lt with h|h
  · subst t
    simp [hx'] at hfx
  rcases ht'.eq_or_lt with h'|h'
  · subst t
    simp only [sub_self,zero_smul,one_smul,zero_sub,neg_eq_zero] at hfx
    exact hx' (hz _ hfx)
  apply hn x hx' (t⁻¹*(1-t)) (mul_pos (inv_pos.mpr h) (sub_pos.mpr h'))
  rw [mul_smul,(inv_smul_eq_iff₀ h.ne').mpr (sub_eq_zero.mp hfx)]

end
end Stability.EvenLS
