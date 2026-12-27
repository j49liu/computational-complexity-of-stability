import Stability.Section11.QEDecision

/-! Close all remaining parameters of a formula, including parameters
whose indices and number depend on the input. -/
noncomputable section
namespace Stability.QE

def slots (u : DNF) := u.flatMap fun g => g.flatMap fun a => a.1.flatMap Prod.fst

def feasible (u : DNF) := ∃ ρ, holds ρ u

theorem feasible_iff (u : DNF) :
    feasible u ↔ holds close (someOf (slots u) u) := by
  rw [holds_someOf]
  refine ⟨?_,fun ⟨τ,_,h⟩ => ⟨τ,h⟩⟩
  rintro ⟨ρ,g,hg,hs⟩
  let τ := fun i => if i ∈ slots u then ρ i else close i
  refine ⟨τ,fun i hi => by simp [τ,hi],g,hg,fun a ha => ?_⟩
  have he : read τ a.1 = read ρ a.1 := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro m hm
    have ht : m.1.map τ = m.1.map ρ := by
      apply List.map_congr_left
      intro i hi
      have h : i ∈ slots u :=
        List.mem_flatMap.mpr ⟨g,hg,List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨m,hm,hi⟩⟩⟩
      simp [τ,h]
    simp [mono,ht]
  rw [he]
  exact hs a ha

theorem slots_pr : Primrec slots := by
  have hv : Primrec (fun a : Atom => a.1.flatMap Prod.fst) :=
    Primrec.list_flatMap (g := fun _ => Prod.fst) .fst (Primrec.fst.comp .snd).to₂
  have hc : Primrec (fun g : Clause => g.flatMap fun a => a.1.flatMap Prod.fst) :=
    Primrec.list_flatMap (g := fun _ (a : Atom) => a.1.flatMap Prod.fst) .id (hv.comp .snd).to₂
  exact Primrec.list_flatMap (g := fun _ (g : Clause) =>
    g.flatMap fun a => a.1.flatMap Prod.fst) .id (hc.comp .snd).to₂

theorem feasible_pr : PrimrecPred feasible :=
  (check.comp (someOf_pr.comp slots_pr .id)).of_eq (fun u => (feasible_iff u).symm)

end Stability.QE
