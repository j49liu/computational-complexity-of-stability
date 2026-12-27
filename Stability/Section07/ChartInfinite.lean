import Stability.Section07.ChartClock

/-! # Joining an integer-indexed family of solution arcs

A positive lower bound on durations makes the schedule cover the
whole real line. The endpoint equalities extend each half-open piece
to its closed interval. At a junction the two one-sided derivatives
agree because both arcs solve the same autonomous equation. -/
namespace Stability.Radial.Lift.Chart
open Set

theorem infinite_glue {G : U → U} {K : Set U} {δ : ℝ}
    (D : ℤ → ℝ) (g : ℤ → ℝ → U) (hp : 0 < δ) (hl : ∀ i, δ ≤ D i)
    (he : ∀ i, g i (D i) = g (i+1) 0)
    (hg : ∀ i, ∀ s ∈ Icc 0 (D i), HasDerivAt (g i) (G (g i s)) s ∧ g i s ∈ K) :
    ∃ (t : ℤ → ℝ) (v : ℝ → U), t 0 = 0 ∧ (∀ i, t (i+1) = t i + D i) ∧
      StrictMono t ∧ (∀ s, ∃ i, s ∈ Ico (t i) (t (i+1))) ∧
      (∀ i s, s ∈ Icc (t i) (t (i+1)) → v s = g i (s - t i)) ∧
      ∀ s, HasDerivAt v (G (v s)) s ∧ v s ∈ K := by
  obtain ⟨t,h₀,step,mono,cover⟩ := schedule D hp hl 0
  choose j hj using (show ∀ s, ∃ i, s ∈ Ico (t i) (t (i+1)) from cover)
  let v (s : ℝ) := g (j s) (s - t (j s))
  have piece (i : ℤ) (s : ℝ) (hs : s ∈ Ico (t i) (t (i+1))) :
      v s = g i (s - t i) := by
    have h₁ := mono.lt_iff_lt.mp ((hj s).1.trans_lt hs.2)
    have h₂ := mono.lt_iff_lt.mp (hs.1.trans_lt (hj s).2)
    have hi : j s = i := by omega
    simp only [v,hi]
  have agree (i : ℤ) (s : ℝ) (hs : s ∈ Icc (t i) (t (i+1))) :
      v s = g i (s - t i) := by
    rcases hs.2.eq_or_lt with h|h
    · subst s
      rw [piece (i+1) _ (left_mem_Ico.mpr (mono (by omega))),sub_self,
        show t (i+1) - t i = D i by rw [step]; ring,he]
    exact piece i s ⟨hs.1,h⟩
  have local_arc (i : ℤ) (s : ℝ) (hs : s ∈ Icc (t i) (t (i+1))) :
      HasDerivWithinAt v (G (v s)) (Icc (t i) (t (i+1))) s ∧ v s ∈ K := by
    have shift : MapsTo (fun r => r - t i) (Icc (t i) (t (i+1))) (Icc 0 (D i)) :=
      fun _ hr => ⟨sub_nonneg.mpr hr.1,sub_le_iff_le_add'.mpr ((step i) ▸ hr.2)⟩
    obtain ⟨hd,hm⟩ := hg i _ (shift hs)
    have h := hd.hasDerivWithinAt.scomp s ((hasDerivAt_id' s).sub_const (t i)).hasDerivWithinAt shift
    rw [one_smul] at h
    rw [agree i _ hs]
    exact ⟨h.congr (agree i) (agree i _ hs),hm⟩
  refine ⟨t,v,h₀,step,mono,cover,agree,fun s => ?_⟩
  obtain ⟨i,hi⟩ := cover s
  obtain ⟨hd,hm⟩ := local_arc i s ⟨hi.1,hi.2.le⟩
  refine ⟨?_,hm⟩
  rcases hi.1.eq_or_lt with hs|hs
  · subst s
    have hprev : t (i-1) < t i := mono (by omega)
    have left := (local_arc (i-1) (t i) (by simpa using right_mem_Icc.mpr hprev.le)).1
    rw [sub_add_cancel] at left
    have both := left.union hd
    rw [Icc_union_Icc_eq_Icc hprev.le hi.2.le] at both
    exact both.hasDerivAt (Icc_mem_nhds hprev hi.2)
  exact hd.hasDerivAt (Icc_mem_nhds hs hi.2)

end Stability.Radial.Lift.Chart
