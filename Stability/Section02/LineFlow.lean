import Stability.Section02.Tests

/-! # Two independent copies of a scalar equation

The diagonal product preserves all three stability tests and every
homogeneity identity. The argument compares individual solutions,
without assuming that a total flow exists. -/
noncomputable section
namespace Stability.Line
open Plane Pad Power Filter Topology

def pair (x : Fin 2 → ℝ) : Space 0 := (x,0)
def field (F : ℝ → ℝ) (x : Space 0) := pair (fun i => F (x.1 i))

@[simp] theorem norm_pair (x : Fin 2 → ℝ) : ‖pair x‖ = ‖x‖ := by
  rw [pair,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]

theorem norm_first (x : Space 0) : ‖x.1‖ = ‖x‖ := by
  have h : pair x.1 = x := Prod.ext rfl (Subsingleton.elim _ _)
  exact (norm_pair _).symm.trans (congrArg norm h)

theorem norm_select (x : Space 0) (i : Fin 2) : ‖x.1 i‖ ≤ ‖x‖ :=
  (norm_le_pi_norm x.1 i).trans_eq (norm_first x)

theorem zero {F : ℝ → ℝ} (h : F 0 = 0) : field F 0 = 0 := by
  apply Prod.ext
  · exact funext fun _ => h
  rfl

theorem homogeneous {F : ℝ → ℝ} {d : ℕ} (h : Homogeneous d F) : Homogeneous d (field F) := by
  intro c x
  exact Prod.ext (funext fun i => h c (x.1 i)) (Subsingleton.elim _ _)

variable {F : ℝ → ℝ} {x : Space 0}

theorem project {γ : ℝ → Space 0} (h : ODE.Solves (field F) x γ) (i : Fin 2) :
    ODE.Solves F (x.1 i) (fun t => (γ t).1 i) :=
  ⟨congrArg (fun z : Space 0 => z.1 i) h.1,fun t ht => hasDerivWithinAt_pi.mp (h.2 t ht).fst i⟩

theorem lift {γ : Fin 2 → ℝ → ℝ} (h : ∀ i, ODE.Solves F (x.1 i) (γ i)) :
    ODE.Solves (field F) x (fun t => pair (fun i => γ i t)) := by
  refine ⟨Prod.ext (funext fun i => (h i).1) (Subsingleton.elim _ _),fun t ht => ?_⟩
  have ha : HasDerivWithinAt (fun t => fun i => γ i t) (fun i => F (γ i t)) (Set.Ici 0) t :=
    hasDerivWithinAt_pi.mpr fun i => (h i).2 t ht
  exact ha.prodMk (hasDerivAt_const t (0 : Extra 0)).hasDerivWithinAt

theorem basin : ODE.Basin (field F) x ↔ ∀ i, ODE.Basin F (x.1 i) := by
  constructor
  · rintro ⟨γ,hγ,h⟩ i
    exact ⟨_,project hγ i,tendsto_pi_nhds.mp h.fst_nhds i⟩
  intro h
  choose γ hγ hc using h
  have ht : Tendsto (fun t => fun i => γ i t) atTop (𝓝 (0 : Fin 2 → ℝ)) :=
    tendsto_pi_nhds.mpr hc
  exact ⟨_,lift hγ,ht.prodMk_nhds tendsto_const_nhds⟩

theorem ls (F : ℝ → ℝ) : ODE.LS (field F) ↔ ODE.LS F := by
  constructor
  · intro h ε hε
    obtain ⟨δ,hδ,hd⟩ := h ε hε
    refine ⟨δ,hδ,fun y hy => ?_⟩
    let z := pair (fun _ => y)
    have hz : ‖z‖ < δ := by
      rw [show z = _ from rfl,norm_pair]
      exact (pi_norm_lt_iff hδ).mpr fun _ => hy
    obtain ⟨⟨γ,hγ⟩,hb⟩ := hd z hz
    refine ⟨⟨_,project hγ 0⟩,fun η hη t ht => ?_⟩
    have hl := lift (x := z) (γ := fun _ => η) (fun _ => hη)
    exact (norm_select _ 0).trans_lt (hb _ hl t ht)
  intro h ε hε
  obtain ⟨δ,hδ,hd⟩ := h ε hε
  refine ⟨δ,hδ,fun x hx => ?_⟩
  have hi (i : Fin 2) := hd _ ((norm_select x i).trans_lt hx)
  choose γ hγ using fun i => (hi i).1
  refine ⟨⟨_,lift hγ⟩,fun η hη t ht => ?_⟩
  rw [← norm_first]
  exact (pi_norm_lt_iff hε).mpr fun i => (hi i).2 _ (project hη i) t ht

theorem las (F : ℝ → ℝ) : ODE.LAS (field F) ↔ ODE.LAS F := by
  rw [ODE.LAS,ls,ODE.LAS]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨δ,hδ,hd⟩
    refine ⟨δ,hδ,fun y hy => ?_⟩
    exact (basin.mp (hd (pair (fun _ => y))
      (by rw [norm_pair]; exact (pi_norm_lt_iff hδ).mpr fun _ => hy))) 0
  rintro ⟨δ,hδ,hd⟩
  exact ⟨δ,hδ,fun x hx => basin.mpr fun i => hd _ ((norm_select x i).trans_lt hx)⟩

theorem gas (F : ℝ → ℝ) : ODE.GAS (field F) ↔ ODE.GAS F := by
  rw [ODE.GAS,ls,ODE.GAS]
  exact and_congr_right fun _ =>
    ⟨fun h y => (basin.mp (h (pair (fun _ => y)))) 0,fun h _ => basin.mpr fun _ => h _⟩

end Stability.Line
