import Stability.Section06.PeriodSegmentRead
import Stability.Section04.Fresh

/-! # A single symbolic realization between two section crossings

The only continuation input concerns the next tube at an individual
visit. Compactness of the two interior levels rules out accumulation.
The endpoint coordinates determine the decoder at each junction. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment.Network
open Set Stack Routing.Cross Filter Topology
open Stability.Period.Section (E)

variable {V J : Type} {b : ℕ} {R η A B a c : ℝ} {N : Set U} {G : U → U}
  {g : Graph V J b} {γ : ℝ → U} {i k : V} {x y : E} {l : List J}

/-- The actual intervals and their common section coordinates. -/
inductive Path (p : Network N G R η g) (γ : ℝ → U) :
    ℝ → V → E → List J → ℝ → V → E → Prop where
  | nil {a : ℝ} {i : V} {x : E} : x ∈ square η → γ a = (p.site i).embed x → Path p γ a i x [] a i x
  | cons {a c d : ℝ} {j : J} {k : V} {x y z : E} {l : List J} :
    (p.tube j).Crosses γ a c x y → Path p γ c (g.dst j) y l d k z →
    Path p γ a (g.src j) x (j::l) d k z

variable {p : Network N G R η g}

theorem Path.run (hp : p.Path γ a i x l c k y) (h : Width b R η) :
    Run g i ((p.site i).read b x) l k ((p.site k).read b y) := by
  induction hp with
  | nil => exact .nil
  | cons hc _ ih => exact .cons (hc.matches h) ih

theorem Path.writes (hp : p.Path γ a i x l c k y) (h : Width b R η)
    {m : Memory} (hm : ∀ j, Fresh R η (m j) ((p.site i).real x j)) :
    (∀ j, |(p.site k).real y j| ≤ η) ∧
    ∀ j, Fresh R η ((l.map g.action).foldl update m j) ((p.site k).real y j) := by
  induction hp generalizing m with
  | nil hx => exact ⟨Site.bound _ h hx,hm⟩
  | cons hc _ ih => exact ih ((hc.port h).fresh (by linarith [h.large]) h.thin hm)

/-- A display uses only the unmatched writes in this part of the path. -/
theorem Path.sentinels (hp : p.Path γ a i x l c k y) (h : Width b R η)
    {j : ℕ} (hs : Sentinels (l.map g.action) j) :
    ∃ (w : List ℕ) (u v : ℝ), w.length = j ∧ |u| ≤ η ∧ |v| ≤ η ∧
      (p.site k).real y true = Angle.encode R (w ++ [1]) u ∧
      (p.site k).real y false = Angle.encode R (w ++ [2]) v := by
  obtain ⟨w,m,n,hl,hm,hn⟩ := hs
  obtain ⟨bound,fresh⟩ := hp.writes h (m := fun _ => []) (fun _ => .nil _)
  change ∀ i, Fresh R η (written (l.map g.action) i) ((p.site k).real y i) at fresh
  have hu := fresh true
  have hv := fresh false
  rw [hm] at hu
  rw [hn] at hv
  obtain ⟨u,hu,eu⟩ := hu.prefix (bound _)
  obtain ⟨v,hv,ev⟩ := hv.prefix (bound _)
  exact ⟨w,u,v,hl,hu,hv,eu,ev⟩

/-- At any section before the final time, the local forward motion
exits the chosen tube by the next section. -/
def Continues (p : Network N G R η g) (γ : ℝ → U) (A B : ℝ) :=
  ∀ a ∈ Ico A B, ∀ i, ∀ x ∈ square η, γ a = (p.site i).embed x →
    ∃ (j : J) (c : ℝ) (y : E), g.src j = i ∧ c ≤ B ∧ (p.tube j).Crosses γ a c x y

/-- Sections at distinct vertices are disjoint and each is embedded. -/
def Distinct (p : Network N G R η g) :=
  ∀ i k, ∀ x ∈ square η, ∀ y ∈ square η,
    (p.site i).embed x = (p.site k).embed y → i = k ∧ x = y

variable [Finite J]

theorem delay (hs : ∀ j, (p.tube j).Separated) (hγ : ContinuousOn γ (Icc A B)) :
    ∃ ε > 0, ∀ j, ∀ {a c : ℝ} {x y : E}, A ≤ a → c ≤ B →
      (p.tube j).Crosses γ a c x y → ε ≤ c-a := by
  have hd := eventually_all.mpr (fun j => (hs j).delay hγ)
  have h₀ : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  exact (h₀.and hd).exists

omit [Finite J] in
theorem Path.duration (hp : p.Path γ a i x l c k y) {ε : ℝ}
    (hd : ∀ j, ∀ {u v : ℝ} {z w : E}, A ≤ u → v ≤ B →
      (p.tube j).Crosses γ u v z w → ε ≤ v-u)
    (ha : A ≤ a) (hc : c ≤ B) :
    a ≤ c ∧ l.length * ε ≤ c-a := by
  induction hp with
  | nil => simp
  | @cons u v d j k x y z l ht _ ih =>
    obtain ⟨hle,hb⟩ := ih (ha.trans ht.1) hc
    have hf := hd j ha (hle.trans hc) ht
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ⟨ht.1.trans hle,by linarith⟩

/-- The bound applies to every possible decomposition of this trajectory.
The path obtained in the second conjunct carries one consistent pair of
word stacks at every section, including the two end sections. -/
theorem finite_path (h : Width b R η) (hd : p.Distinct) (hs : ∀ j, (p.tube j).Separated)
    (hγ : ContinuousOn γ (Icc A B)) (hn : p.Continues γ A B) (hab : A ≤ B)
    (hx : x ∈ square η) (hy : y ∈ square η)
    (ha : γ A = (p.site i).embed x) (hb : γ B = (p.site k).embed y) :
    (∃ ε > 0, ∀ {l}, p.Path γ A i x l B k y → l.length * ε ≤ B-A) ∧
    ∃ l, p.Path γ A i x l B k y ∧ Run g i ((p.site i).read b x) l k ((p.site k).read b y) := by
  obtain ⟨ε,he,hgap⟩ := delay hs hγ
  refine ⟨⟨ε,he,fun hp => (hp.duration hgap le_rfl le_rfl).2⟩,?_⟩
  have aux (n : ℕ) (a : ℝ) (i : V) (x : E) (ha : A ≤ a) (hle : a ≤ B)
      (hu : B-a < n * ε) (hx : x ∈ square η) (heq : γ a = (p.site i).embed x) :
      ∃ l, p.Path γ a i x l B k y := by
    induction n generalizing a i x with
    | zero => simp only [Nat.cast_zero,zero_mul] at hu; linarith
    | succ n ih =>
      rcases hle.eq_or_lt with rfl|hlt
      · obtain ⟨rfl,rfl⟩ := hd i k x hx y hy (heq.symm.trans hb)
        exact ⟨[],.nil hx heq⟩
      obtain ⟨j,c,z,rfl,hc,ht⟩ := hn a ⟨ha,hlt⟩ i x hx heq
      obtain ⟨_,hz,_,hz',_⟩ := ht.endpoints h
      have bound := hgap j ha hc ht
      rw [Nat.cast_succ,add_mul,one_mul] at hu
      obtain ⟨l,hl⟩ := ih c (g.dst j) z (ha.trans ht.1) hc (by linarith) hz hz'
      exact ⟨_,.cons ht hl⟩
  obtain ⟨n,hm⟩ := exists_nat_gt ((B-A)/ε)
  obtain ⟨l,hl⟩ := aux n A i x le_rfl hab ((div_lt_iff₀ he).mp hm) hx ha
  exact ⟨l,hl,hl.run h⟩

end Stability.Period.Routing.Chart.Segment.Network
