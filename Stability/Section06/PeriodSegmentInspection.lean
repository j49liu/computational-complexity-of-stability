import Stability.Section06.PeriodSegmentContinuation
import Stability.Section06.PeriodChartTrackedNetwork

/-! # One polynomial gauge for every fresh display on a finite path

Cut the path at both ends of a display. Only the middle list of
transfers enters the sentinel test. The two discarded parts can
start and finish at arbitrary sections. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Stack Routing.Cross Filter Topology
open Stability.Period.Section (E)

variable {V J : Type} {b : ℕ} {R η A B : ℝ} {g : Graph V J b} {G : U → U}
  {N : Set U} {n : Network N G R η g} {γ : ℝ → U} {i k : V} {x y : E}

namespace Network.Path

theorem finish {l : List J} (hp : n.Path γ A i x l B k y) :
    γ B = (n.site k).embed y ∧ y ∈ square η ∧ A ≤ B := by
  induction hp with
  | nil hx he => exact ⟨he,hx,le_rfl⟩
  | cons hm _ ih => exact ⟨ih.1,ih.2.1,hm.1.trans ih.2.2⟩

theorem cut {l r : List J} (hp : n.Path γ A i x (l ++ r) B k y) (h : Width b R η) :
    ∃ (c : ℝ) (s : V) (z : E), n.Path γ A i x l c s z ∧ n.Path γ c s z r B k y := by
  induction l generalizing A i x with
  | nil =>
    refine ⟨A,i,x,?_,hp⟩
    cases hp with
    | nil hx he => exact .nil hx he
    | cons hc _ =>
      obtain ⟨hx,_,he,_⟩ := hc.endpoints h
      exact .nil hx he
  | cons j l ih =>
    rw [List.cons_append] at hp
    cases hp with
    | cons hc ht =>
      obtain ⟨c,s,z,ha,hb⟩ := ih ht
      exact ⟨c,s,z,.cons hc ha,hb⟩

end Network.Path

variable {K S : Set U} {T : Set (U × Form)} {d : Success} {L : Poly}
    {p : U → Z} {X Y : U → ℝ} {a : Actions}

/-- The geometric hypotheses on a site identify its actual decoder
and place its middle section in the inspection plane. -/
def InspectionSite (f : Realized d K T L) (p : U → Z) (a : Actions) (s : Site N R η) :=
  ∀ z ∈ square η, s.embed z ∈ K ∧ read L (s.embed z) = 0 ∧ p (s.embed z) .base = 1 ∧
    f.codes p a (s.embed z) = s.real z

def Inspects (f : Realized d K T L) (p : U → Z) (a : Actions) (η δ : ℝ) (q : ℚ) :=
  ∀ {V J : Type} [Finite J] {b : ℕ} {g : Graph V J b} {N : Set U} {R : ℝ}
    (n : Network N (eval f.G) R η g), Width b R η → n.Distinct →
    (∀ j, (n.tube j).Separated) → ∀ {A B : ℝ} {γ : ℝ → U} {i k : V} {x y : E},
    (∀ z ∈ Icc A B, HasDerivAt γ (eval f.G (γ z)) z) → n.Ports γ A B → n.Clear k → A ≤ B →
    x ∈ square η → y ∈ square η → γ A = (n.site i).embed x → γ B = (n.site k).embed y →
    ∃ l, n.Path γ A i x l B k y ∧ Run g i ((n.site i).read b x) l k ((n.site k).read b y) ∧
      ∀ (l₀ m l₁ : List J) (j : ℕ), l = l₀ ++ m ++ l₁ → Sentinels (m.map g.action) j →
        ∃ (u v : ℝ) (s t : V) (z w : E), n.Path γ A i x l₀ u s z ∧ n.Path γ u s z m v t w ∧
          n.Path γ v t w l₁ B k y ∧
          (InspectionSite f p a (n.site t) →
            |read (f.gauge q) (γ v) / Angle.scale 1 R j - 1| < δ/40)

theorem tracked_segments (h : Paths S p) (hk : IsCompact K) (hs : K ⊆ S)
    (hp : ∀ x ∈ K, ContDiffAt ℝ 2 p x)
    (hz : ∀ x ∈ K, read L x = 0 → ∀ᶠ w in 𝓝 x, p w .angle = 0)
    (hx : ∀ x ∈ K, ContDiffAt ℝ 1 X x) (hy : ∀ x ∈ K, ContDiffAt ℝ 1 Y x)
    (ht : IsCompact T) (hsub : ∀ t ∈ T, t.1 ∈ K)
    (hf : ∀ t ∈ T, Frame a p X Y t.1 t.2) (hd : d.disk ⊆ K)
    (hfd : ∀ x ∈ d.disk, Frame a p X Y x vertical)
    {δ η : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/100) (hη : η < δ/1000)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (f : Realized d K T L) (q : ℚ), f.Tracks p ∧
      Close K ε p f.F ∧ Close K ε X (read f.X) ∧ Close K ε Y (read f.Y) ∧
      Inspects f p a η δ q := by
  obtain ⟨f,q,hf,hF,hX,hY,hm⟩ := tracked_network h hk hs hp hz hx hy ht hsub hf hd hfd
    hδ hδ' hη he
  refine ⟨f,q,hf,hF,hX,hY,?_⟩
  intro V J _ b g N R n hw hd hs A B γ i k x y hγ ht hc hab hx hy ha hb
  have hg : ContDiff ℝ 1 (eval f.G) := contDiff_pi.mpr
    (fun j => contDiff_iff_contDiffAt.mpr (read_smooth (f.G j)))
  obtain ⟨l,hl,hr⟩ := Network.decode hw hd hs hg.locallyLipschitz hγ ht hc hab hx hy ha hb
  refine ⟨l,hl,hr,?_⟩
  intro l₀ m l₁ j he hsent
  rw [he] at hl
  obtain ⟨v,t,w,hl,h₁⟩ := hl.cut hw
  obtain ⟨u,s,z,h₀,hm'⟩ := hl.cut hw
  refine ⟨u,v,s,t,z,w,h₀,hm',h₁,?_⟩
  intro hi
  obtain ⟨word,c,e,rfl,hc,he,h₁,h₂⟩ := hm'.sentinels hw hsent
  obtain ⟨hv,hw',_⟩ := hm'.finish
  obtain ⟨hK,hL,hp,hcode⟩ := hi w hw'
  rw [hv]
  rw [← hcode] at h₁ h₂
  exact hm _ hK hL hp R c e word (by linarith [hw.large]) hc he h₁ h₂

end Stability.Period.Routing.Chart.Segment
