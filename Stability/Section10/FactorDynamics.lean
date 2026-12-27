import Stability.Section10.DegreeTransfer

/-! # Independent products with a globally asymptotically stable factor

The projections and the pairing of solutions require no uniqueness.
Bounds and the return condition apply to every forward solution. -/
noncomputable section
namespace Stability.Factor
open Plane DegreePad Filter Topology

def product {E H : Type} (F : E → E) (G : H → H) (p : E × H) := (F p.1,G p.2)

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {F : E → E} {G : H → H}

theorem project {p : E × H} {v : ℝ → E × H} (h : ODE.Solves (product F G) p v) :
    ODE.Solves F p.1 (Prod.fst ∘ v) ∧ ODE.Solves G p.2 (Prod.snd ∘ v) :=
  ⟨⟨congrArg Prod.fst h.1,fun t ht => hasFDerivAt_fst.comp_hasDerivWithinAt t (h.2 t ht)⟩,
   ⟨congrArg Prod.snd h.1,fun t ht => hasFDerivAt_snd.comp_hasDerivWithinAt t (h.2 t ht)⟩⟩

theorem combine {x : E} {y : H} {v : ℝ → E} {w : ℝ → H}
    (hv : ODE.Solves F x v) (hw : ODE.Solves G y w) :
    ODE.Solves (product F G) (x,y) (fun t => (v t,w t)) :=
  ⟨Prod.ext hv.1 hw.1,fun t ht => (hv.2 t ht).prodMk (hw.2 t ht)⟩

theorem basin (F : E → E) (hgas : ODE.GAS G) (p : E × H) :
    ODE.Basin (product F G) p ↔ ODE.Basin F p.1 := by
  constructor
  · rintro ⟨v,hv,ht⟩
    exact ⟨_,(project hv).1,ht.fst_nhds⟩
  rintro ⟨v,hv,ht⟩
  obtain ⟨w,hw,hu⟩ := hgas.2 p.2
  exact ⟨_,combine hv hw,ht.prodMk_nhds hu⟩

theorem product_ls (F : E → E) (hg : ODE.LS G) : ODE.LS (product F G) ↔ ODE.LS F := by
  constructor
  · intro h ε hε
    obtain ⟨δ,hδ,hd⟩ := h ε hε
    refine ⟨δ,hδ,fun x hx => ?_⟩
    obtain ⟨⟨v,hv⟩,hb⟩ := hd (x,0) (by simpa [Prod.norm_def,hδ] using hx)
    obtain ⟨hf,hw⟩ := project hv
    refine ⟨⟨_,hf⟩,fun u hu t ht => ?_⟩
    exact (norm_fst_le _).trans_lt (hb _ (combine hu hw) t ht)
  intro h ε hε
  obtain ⟨δ,hδ,hd⟩ := h ε hε
  obtain ⟨r,hr,he⟩ := hg ε hε
  refine ⟨min δ r,lt_min hδ hr,fun p hp => ?_⟩
  obtain ⟨⟨v,hv⟩,hb⟩ := hd p.1 ((norm_fst_le p).trans_lt (lt_min_iff.mp hp).1)
  obtain ⟨⟨w,hw⟩,hc⟩ := he p.2 ((norm_snd_le p).trans_lt (lt_min_iff.mp hp).2)
  refine ⟨⟨_,combine hv hw⟩,fun u hu t ht => ?_⟩
  obtain ⟨ha,hg'⟩ := project hu
  rw [Prod.norm_def]
  exact max_lt (hb _ ha t ht) (hc _ hg' t ht)

theorem product_las (F : E → E) (hg : ODE.GAS G) :
    ODE.LAS (product F G) ↔ ODE.LAS F := by
  simp only [ODE.LAS,product_ls F hg.1,basin F hg]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨δ,hδ,hd⟩
    exact ⟨δ,hδ,fun x hx => hd (x,0) (by simpa [Prod.norm_def,hδ] using hx)⟩
  rintro ⟨δ,hδ,hd⟩
  exact ⟨δ,hδ,fun x hx => hd x.1 ((norm_fst_le x).trans_lt hx)⟩

theorem product_gas (F : E → E) (hg : ODE.GAS G) :
    ODE.GAS (product F G) ↔ ODE.GAS F := by
  simp only [ODE.GAS,product_ls F hg.1,basin F hg]
  exact and_congr_right fun _ => ⟨fun h x => h (x,0),fun h x => h x.1⟩

theorem product_uniform (hf : Uniform F) (hg : Uniform G) : Uniform (product F G) := by
  intro M
  obtain ⟨B,hB⟩ := hf M
  obtain ⟨C,hC⟩ := hg M
  refine ⟨max B C,fun p hp => ?_⟩
  obtain ⟨⟨v,hv⟩,hb⟩ := hB p.1 ((norm_fst_le p).trans hp)
  obtain ⟨⟨w,hw⟩,hc⟩ := hC p.2 ((norm_snd_le p).trans hp)
  refine ⟨⟨_,combine hv hw⟩,fun u hu t ht => ?_⟩
  obtain ⟨ha,hd⟩ := project hu
  rw [Prod.norm_def]
  exact max_le_max (hb _ ha t ht) (hc _ hd t ht)

theorem product_trivial (hf : Trivial F) (hg : Trivial G) : Trivial (product F G) := by
  intro p v hv T hT he t ht
  obtain ⟨ha,hb⟩ := project hv
  exact Prod.ext (hf _ _ ha T hT (congrArg Prod.fst he) t ht)
    (hg _ _ hb T hT (congrArg Prod.snd he) t ht)

theorem product_preserves (F : E → E) (hgas : ODE.GAS G) (hb : Uniform G) (hp : Trivial G) :
    Preserves (product F G) F :=
  ⟨product_ls F hgas.1,product_las F hgas,product_gas F hgas,
    fun h => product_uniform h hb,fun h => product_trivial h hp⟩

end Stability.Factor

