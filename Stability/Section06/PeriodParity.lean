import Stability.Section06.PeriodColor

/-! # Gluing the signs along edge tubes

A vertex box is a chart with no levels. In each edge tube take the
product of one sign per marked level, switching from +1 to −1 as the
longitudinal coordinate increases through that level. The product
returns to +1 at the other end precisely because the number of levels
is even. Thus all charts agree on overlaps. -/

noncomputable section
namespace Stability.Period.Routing
open Set Filter Topology

variable {ι : Type} {S : Set (Point ι)} {f b : Point ι → ℝ}

structure Tube (ι : Type) where
  region : Set (Point ι)
  time : Point ι → ℝ
  levels : Finset ℝ

namespace Tube

def vertex (V : Set (Point ι)) : Tube ι := ⟨V,fun _ => 0,∅⟩

def atEnd (D : Tube ι) (x : Point ι) :=
  (∀ r ∈ D.levels, D.time x < r) ∨ (∀ r ∈ D.levels, r < D.time x)

/-- A level marks the zero set of the selected crossing type. The
orientation may depend on the crossing. -/
structure Valid (D : Tube ι) (f b : Point ι → ℝ) : Prop where
  opened : IsOpen D.region
  continuousTime : ∀ x ∈ D.region, ContinuousAt D.time x
  even : Even D.levels.card
  marks : ∀ x ∈ D.region, D.time x ∈ D.levels ↔ f x = 0 ∧ 0 < b x
  crosses : ∀ x ∈ D.region, D.time x ∈ D.levels →
    ∃ u : ℝ, |u| = 1 ∧ ∀ᶠ w in 𝓝 x,
      (D.time w < D.time x → u * f w < 0) ∧ (D.time x < D.time w → 0 < u * f w)

theorem vertex_valid (V : Set (Point ι)) (hV : IsOpen V)
    (hn : ∀ x ∈ V, ¬ (f x = 0 ∧ 0 < b x)) : (vertex V).Valid f b where
  opened := hV
  continuousTime _ _ := continuousAt_const
  even := by simp [vertex]
  marks x hx := by simp only [vertex,Finset.notMem_empty,hn x hx]
  crosses _ _ h := (Finset.notMem_empty _ h).elim

/-- In a longitudinal parametrization, a nonzero derivative at each
selected zero supplies the local change of sign in either orientation. -/
theorem valid_of_deriv (D : Tube ι) (ho : IsOpen D.region)
    (ht : ∀ x ∈ D.region, ContinuousAt D.time x) (he : Even D.levels.card)
    (hm : ∀ x ∈ D.region, D.time x ∈ D.levels ↔ f x = 0 ∧ 0 < b x)
    (hd : ∀ x ∈ D.region, D.time x ∈ D.levels →
      ∃ (g : ℝ → ℝ) (d : ℝ), HasDerivAt g d (D.time x) ∧ d ≠ 0 ∧
        ∀ᶠ w in 𝓝 x, f w = g (D.time w)) :
    D.Valid f b := by
  refine ⟨ho,ht,he,hm,?_⟩
  intro x hx hc
  obtain ⟨g,d,hg,hd₀,heq⟩ := hd x hx hc
  have hz : g (D.time x) = 0 := heq.self_of_nhds.symm.trans ((hm _ hx).mp hc).1
  have hu : ∃ u : ℝ, |u| = 1 ∧ 0 < u*d := by
    rcases hd₀.lt_or_gt with hn|hp
    · exact ⟨-1,by norm_num,by linarith⟩
    exact ⟨1,abs_one,by simpa using hp⟩
  obtain ⟨u,hu₁,hu₂⟩ := hu
  have hp := eventually_nhdsWithin_iff.mp
    ((hg.tendsto_slope.const_mul u).eventually_const_lt hu₂)
  refine ⟨u,hu₁,?_⟩
  filter_upwards [(ht x hx).eventually hp,heq] with w hw hf
  have hs (hne : D.time w ≠ D.time x) : 0 < u*f w / (D.time w-D.time x) := by
    simpa only [slope_def_field,hz,sub_zero,hf,mul_div_assoc] using hw hne
  constructor
  · intro hlt
    have h := mul_neg_of_pos_of_neg (hs hlt.ne) (sub_neg.mpr hlt)
    rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne)] at h
  intro hlt
  have h := mul_pos (hs hlt.ne') (sub_pos.mpr hlt)
  rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at h

private def gate (r t : ℝ) : ℝ := if r < t then -1 else 1

def sign (L : Finset ℝ) (t : ℝ) := ∏ r ∈ L, gate r t

theorem abs_sign (L : Finset ℝ) (t : ℝ) : |sign L t| = 1 := by
  rw [sign,Finset.abs_prod]
  refine Finset.prod_eq_one ?_
  intro r _
  unfold gate
  split <;> simp

theorem sign_constant {L : Finset ℝ} {t : Point ι → ℝ} {x : Point ι}
    (hc : ContinuousAt t x) (hn : t x ∉ L) :
    ∀ᶠ w in 𝓝 x, sign L (t w) = sign L (t x) := by
  have hh : ∀ᶠ w in 𝓝 x, ∀ r ∈ L, gate r (t w) = gate r (t x) := by
    refine (eventually_all_finset L).mpr ?_
    intro r hr
    have h : t x ≠ r := fun e => hn (e.symm ▸ hr)
    rcases h.lt_or_gt with h|h
    · filter_upwards [hc.eventually_lt_const h] with w hw
      simp [gate,not_lt.mpr hw.le,not_lt.mpr h.le]
    filter_upwards [hc.eventually_const_lt h] with w hw
    simp [gate,h,hw]
  exact hh.mono (fun _ hw => Finset.prod_congr rfl hw)

variable {D : Tube ι} {x : Point ι}

theorem Valid.sign_at_end (h : D.Valid f b) (he : D.atEnd x) :
    sign D.levels (D.time x) = 1 := by
  rcases he with hl|hr
  · exact Finset.prod_eq_one fun r h' => by simp [gate,not_lt.mpr (hl r h').le]
  calc
    _ = ∏ _ ∈ D.levels, (-1:ℝ) := Finset.prod_congr rfl
      (fun r h' => by simp [gate,hr r h'])
    _ = 1 := by rw [Finset.prod_const,h.even.neg_one_pow]

theorem Valid.on (h : D.Valid f b) (hx : x ∈ D.region) (hc : D.time x ∈ D.levels) :
    ∃ v : ℝ, v ≠ 0 ∧ |v| = 1 ∧
      ∀ᶠ w in 𝓝 x, sign D.levels (D.time w) * |f w| = v * f w := by
  obtain ⟨u,hu,ho⟩ := h.crosses x hx hc
  let L := D.levels.erase (D.time x)
  let a := sign L (D.time x)
  have hv : |-(a*u)| = 1 := by rw [abs_neg,abs_mul,hu,show |a| = 1 from abs_sign ..,one_mul]
  refine ⟨-(a*u),fun h' => by simp [h'] at hv,hv,?_⟩
  have hs := sign_constant (L := L) (h.continuousTime x hx) (Finset.notMem_erase _ _)
  filter_upwards [hs,ho,h.opened.eventually_mem hx] with w hsw how hw
  have he : sign D.levels (D.time w) = gate (D.time x) (D.time w) * a := by
    rw [show a = sign L (D.time w) from hsw.symm]
    exact (Finset.mul_prod_erase D.levels (fun r => gate r (D.time w)) hc).symm
  have ha : |u * f w| = |f w| := by rw [abs_mul,hu,one_mul]
  rw [he,← ha]
  rcases lt_trichotomy (D.time w) (D.time x) with hl|heq|hr
  · rw [gate,ite_eq_right (not_lt.mpr hl.le),abs_of_neg (how.1 hl)]
    ring
  · have hz := ((h.marks w hw).mp (heq.symm ▸ hc)).1
    simp [hz]
  · rw [gate,ite_eq_left hr,abs_of_pos (how.2 hr)]
    ring

end Tube

/-- The charts form an open cover. Two distinct charts may meet only
outside all marked levels in both longitudinal coordinates. Vertex
neighborhoods use `Tube.vertex` and hence satisfy the end condition
at every point. -/
def Parity (S : Set (Point ι)) (f b : Point ι → ℝ) : Prop :=
  ∃ U : Set (Tube ι),
    (∀ x ∈ S, ∃ D ∈ U, x ∈ D.region) ∧
    (∀ D ∈ U, D.Valid f b) ∧
    ∀ D ∈ U, ∀ E ∈ U, D ≠ E → ∀ x ∈ D.region, x ∈ E.region → D.atEnd x

/-- A union of open vertex regions and an indexed collection of edge
tubes suffice. Tubes need only be disjoint away from their ends. -/
theorem Parity.of_tubes {α : Type} (V : Set (Point ι)) (U : α → Tube ι)
    (hv : IsOpen V) (hn : ∀ x ∈ V, ¬ (f x = 0 ∧ 0 < b x))
    (cover : ∀ x ∈ S, x ∈ V ∨ ∃ i, x ∈ (U i).region)
    (valid : ∀ i, (U i).Valid f b)
    (ends : ∀ i x, x ∈ (U i).region → x ∈ V → (U i).atEnd x)
    (overlap : ∀ i j, i ≠ j → ∀ x ∈ (U i).region, x ∈ (U j).region → (U i).atEnd x) :
    Parity S f b := by
  refine ⟨insert (Tube.vertex V) (Set.range U),?_,?_,?_⟩
  · intro x hx
    rcases cover x hx with h|⟨i,hi⟩
    · exact ⟨_,Set.mem_insert _ _,h⟩
    exact ⟨U i,Set.mem_insert_of_mem _ (Set.mem_range_self i),hi⟩
  · rintro D (rfl|⟨i,rfl⟩)
    · exact Tube.vertex_valid V hv hn
    exact valid i
  rintro D (rfl|⟨i,rfl⟩) E hE hne x hx hx'
  · exact Or.inl (by simp [Tube.vertex])
  rcases hE with rfl|⟨j,rfl⟩
  · exact ends i x hx hx'
  exact overlap i j (fun h => hne (congrArg U h)) x hx hx'

theorem Parity.side (h : Parity S f b) : ∃ s, Side S f b s := by
  classical
  obtain ⟨U,hcover,hvalid,hover⟩ := h
  have glue (x : Point ι) : ∃ v : ℝ,
      ∀ D ∈ U, x ∈ D.region → v = Tube.sign D.levels (D.time x) := by
    by_cases hx : ∃ D ∈ U, x ∈ D.region
    · obtain ⟨D,hD,hxD⟩ := hx
      refine ⟨Tube.sign D.levels (D.time x),fun E hE hxE => ?_⟩
      by_cases h : D = E
      · rw [h]
      rw [(hvalid D hD).sign_at_end (hover D hD E hE h x hxD hxE),
        (hvalid E hE).sign_at_end (hover E hE D hD (Ne.symm h) x hxE hxD)]
    exact ⟨1,fun D hD hxD => (hx ⟨D,hD,hxD⟩).elim⟩
  choose s hs using glue
  refine ⟨s,?_,?_⟩
  · intro x hx hz hb
    obtain ⟨D,hD,hxD⟩ := hcover x hx
    have hv := hvalid D hD
    obtain ⟨v,hv₀,hv₁,he⟩ := hv.on hxD ((hv.marks x hxD).mpr ⟨hz,hb⟩)
    refine ⟨v,hv₀,hv₁,?_⟩
    filter_upwards [he,hv.opened.eventually_mem hxD] with w hw hwD
    rwa [hs w D hD hwD]
  intro x hx hn
  obtain ⟨D,hD,hxD⟩ := hcover x hx
  have hv := hvalid D hD
  have ho : D.time x ∉ D.levels := by
    intro he
    obtain ⟨hz,hb⟩ := (hv.marks x hxD).mp he
    exact hn.elim (fun h' => h' hz) (fun h' => h'.not_ge hb.le)
  rw [hs x D hD hxD]
  refine ⟨Tube.abs_sign ..,?_⟩
  filter_upwards [Tube.sign_constant (hv.continuousTime x hxD) ho,
    hv.opened.eventually_mem hxD] with w hw hwD
  exact (hs w D hD hwD).trans hw

end Stability.Period.Routing

