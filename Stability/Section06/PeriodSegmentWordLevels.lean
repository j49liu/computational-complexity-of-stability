import Stability.Section06.PeriodSegmentTiming

/-! # Counting marked times of a loop word

Each interior time of a letter has a unique preimage under the clock
for that occurrence. Distinct occurrences have disjoint running
intervals, even when the same letter appears more than once. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Tube.Motion
open Set Real

variable {x y : ℝ} (s : Pull.System x y)

private theorem running_argument {w l : List Loop} {t : ℝ}
    (ht : clock w l t ∈ Ioo (0:ℝ) 1) :
    2*(scale w t - l.length)-1/2 ∈ Ioo (0:ℝ) 1 := by
  constructor
  · by_contra! hn
    exact ht.1.ne' (smoothTransition.zero_of_nonpos hn)
  · by_contra! hn
    exact ht.2.ne (smoothTransition.one_of_one_le hn)

theorem clock_slot {w l : List Loop} {t : ℝ}
    (ht : clock w l t ∈ Ioo (0:ℝ) 1) :
    scale w t ∈ Ioo (l.length:ℝ) (l.length+1) := by
  obtain ⟨h₁,h₂⟩ := running_argument ht
  constructor <;> linarith

theorem clock_injective {w l : List Loop} {t u : ℝ}
    (ht : clock w l t ∈ Ioo (0:ℝ) 1) (he : clock w l t = clock w l u) : t = u := by
  have hm : StrictMonoOn smoothTransition (Ioo (0:ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) smoothTransition.continuous.continuousOn
      (fun _ ha => transition_positive (interior_subset ha))
  have hu : clock w l u ∈ Ioo (0:ℝ) 1 := he ▸ ht
  have ha := hm.injOn (running_argument ht) (running_argument hu) he
  have hb : scale w t = scale w u := by linarith
  unfold scale at hb
  exact mul_left_cancel₀ (by positivity : (2:ℝ)*w.length+2 ≠ 0) (sub_left_inj.mp hb)

include s

theorem clock_levels {w l : List Loop} {i : Loop} {r : List Loop}
    (hw : w = l ++ i :: r) (L : Finset ℝ) (hL : ∀ t ∈ L, t ∈ Ioo (0:ℝ) 1) :
    ∃ M : Finset ℝ, M.card = L.card ∧ ∀ t, t ∈ M ↔ clock w l t ∈ L := by
  classical
  have hs (u : L) : ∃ t, clock w l t = u.val := by
    have hu := hL u.val u.property
    obtain ⟨t,_,_,he⟩ := covers s w hw (u := u.val) ⟨hu.1.le,hu.2.le⟩
    exact ⟨t,he⟩
  choose τ hτ using hs
  have hi : Function.Injective τ := fun u v he =>
    Subtype.ext ((hτ u).symm.trans ((congrArg (clock w l) he).trans (hτ v)))
  refine ⟨L.attach.image τ,?_,fun t => ?_⟩
  · rw [Finset.card_image_of_injective _ hi,Finset.card_attach]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u,_,rfl⟩
    rw [hτ]
    exact u.property
  intro ht
  let u : L := ⟨clock w l t,ht⟩
  exact ⟨u,L.mem_attach u,(clock_injective (hL _ ht) (hτ u).symm).symm⟩

private theorem suffix_levels (w : List Loop) (L : Loop → Finset ℝ)
    (hi : ∀ i, ∀ t ∈ L i, t ∈ Ioo (0:ℝ) 1) (hp : ∀ i, Even (L i).card)
    (a b : List Loop) (hw : w = a ++ b) :
    ∃ M : Finset ℝ, Even M.card ∧ ∀ t, t ∈ M ↔
      ∃ l i r, b = l ++ i :: r ∧ clock w (a ++ l) t ∈ L i := by
  classical
  induction b generalizing a with
  | nil =>
    refine ⟨∅,⟨0,rfl⟩,fun t => ?_⟩
    simp
  | cons i b ih =>
    obtain ⟨M,hM,hm⟩ := clock_levels s hw (L i) (hi i)
    obtain ⟨N,hN,hn⟩ := ih (a ++ [i]) (by simpa using hw)
    have hd : Disjoint M N := by
      apply Finset.disjoint_left.mpr
      intro t h₁ h₂
      obtain ⟨l,j,r,_,ht⟩ := (hn t).mp h₂
      have ha := (clock_slot (hi i _ ((hm t).mp h₁))).2
      have hb := (clock_slot (hi j _ ht)).1
      simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one] at hb
      linarith [Nat.cast_nonneg (α := ℝ) l.length]
    refine ⟨M ∪ N,?_,fun t => ?_⟩
    · rw [Finset.card_union_of_disjoint hd,hM]
      exact (hp i).add hN
    rw [Finset.mem_union,hm,hn]
    constructor
    · rintro (ht|⟨l,j,r,he,ht⟩)
      · exact ⟨[],i,b,rfl,by simpa using ht⟩
      exact ⟨i :: l,j,r,by rw [List.cons_append,he],by simpa using ht⟩
    rintro ⟨l,j,r,he,ht⟩
    cases l with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      exact .inl (by simpa using ht)
    | cons k l =>
      obtain ⟨rfl,hb⟩ := List.cons.inj he
      exact .inr ⟨l,j,r,hb,by simpa using ht⟩

theorem word_levels (F B : Z → ℝ) (h0 : F (basepoint x y) ≠ 0)
    (lev : ∀ i, ∃ L : Finset ℝ, Even L.card ∧ ∀ t, t ∈ L ↔
      t ∈ Icc (0:ℝ) 1 ∧ F (loop s i t) = 0 ∧ 0 < B (loop s i t)) (w : List Loop) :
    ∃ L : Finset ℝ, Even L.card ∧ ∀ t, t ∈ L ↔
      F (word s w t).1 = 0 ∧ 0 < B (word s w t).1 := by
  choose L hp hL using lev
  have hi (i) (u : ℝ) (hu : u ∈ L i) : u ∈ Ioo (0:ℝ) 1 := by
    obtain ⟨⟨h₁,h₂⟩,he,_⟩ := (hL i u).mp hu
    exact ⟨h₁.lt_of_ne fun h => h0 (by rwa [← h,loop_zero] at he),
      h₂.lt_of_ne fun h => h0 (by rwa [h,loop_one] at he)⟩
  obtain ⟨M,hM,hm⟩ := suffix_levels s w L hi hp [] w rfl
  refine ⟨M,hM,fun t => ?_⟩
  rw [hm]
  simp only [List.nil_append]
  constructor
  · rintro ⟨l,i,r,hw,ht⟩
    obtain ⟨h₁,h₂⟩ := clock_slot (hi i _ ht)
    rw [word_piece s hw (t := t) ⟨by linarith,by linarith⟩]
    exact ((hL _ _).mp ht).2
  rintro ⟨he,hb⟩
  have hr : (word s w t).1 ≠ basepoint x y := fun h => h0 (by rwa [h] at he)
  obtain ⟨l,i,r,hw,_,_,hh⟩ := word_running s w hr
  rw [hh.self_of_nhds] at he hb
  exact ⟨l,i,r,hw,(hL _ _).mpr ⟨clock_mem _ _ _,he,hb⟩⟩

end Stability.Period.Routing.Chart.Tube.Motion
