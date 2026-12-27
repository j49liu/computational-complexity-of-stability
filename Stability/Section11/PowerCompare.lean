import Stability.Section11.PowerHorner
import Stability.Section11.QEProjection

/-! Compare the truth values of a sign formula at two different
positive tolerances. The tolerance occupies slot zero. Slot one
is the prescribed radius for the nearby zero. -/
noncomputable section
namespace Stability.PowerBound
open Filter Set Topology

open QE (Env DNF Row read holds line)
open PlanarHgas.Sturm

def expand (j : ℕ) (p : Row) : List Row :=
  (List.range ((line j p).height+1)).map (line j p).row

def rows (u : DNF) := u.flatMap fun g => g.map Prod.fst
def tests (u : DNF) := (rows u).flatMap fun p => (expand 0 p).flatMap (expand 1)

def insert (ρ : ℕ → Env) (j : ℕ) (s : Rate) : ℕ → Env :=
  fun i => Function.update (ρ i) j (s.val i)

def input (ρ : ℕ → Env) (s t : Rate) := insert (insert ρ 1 s) 0 t

def entries (ρ : ℕ → Env) (j : ℕ) (p : Row) (k i : ℕ) :=
  read (ρ i) ((line j p).row k)

theorem split_row (ρ : ℕ → Env) (j : ℕ) (s : Rate) (p : Row) :
    (fun i => read (insert ρ j s i) p) =
      horner (entries ρ j p) ((line j p).height+1) s := by
  funext i
  rw [insert,← QE.line_spec,Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_of_le (QE.Line.height_bound (ρ i) (line j p))),horner]
  simp only [entries,QE.Line.row_spec]

variable {ρ : ℕ → Env} {r s t v : Rate}

theorem entries_ready {j : ℕ} {p : Row}
    (h : ∀ q ∈ expand j p, Ready r (fun i => read (ρ i) q)) :
    ∀ k < (line j p).height+1, Ready r (entries ρ j p k) :=
  fun k hk => h _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)

theorem row_ready (hs : Flat r s.val) {j : ℕ} {p : Row}
    (h : ∀ q ∈ expand j p, Ready r (fun i => read (ρ i) q)) :
    Ready s (fun i => read (insert ρ j s i) p) := by
  rw [split_row]
  exact horner_ready hs (entries_ready h)

theorem row_sign (ht : Flat s t.val) (hv : Flat s v.val) {p : Row}
    (h : ∀ q ∈ expand 0 p, Ready s (fun i => read (ρ i) q)) :
    ∀ᶠ i in along, sgn (read (insert ρ 0 t i) p) = sgn (read (insert ρ 0 v i) p) := by
  have he := horner_sign ht hv (entries_ready h)
  rw [← split_row,← split_row] at he
  exact he

theorem same_truth {u : DNF} {τ σ : Env}
    (h : ∀ p ∈ rows u, sgn (read τ p) = sgn (read σ p)) :
    holds τ u ↔ holds σ u := by
  have he (g : QE.Clause) (hg : g ∈ u) : QE.sat τ g ↔ QE.sat σ g := by
    apply forall_congr'
    intro a
    apply forall_congr'
    intro ha
    rw [h a.1 (List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨a,ha,rfl⟩⟩)]
  exact ⟨fun ⟨g,hg,hg'⟩ => ⟨g,hg,(he g hg).mp hg'⟩,fun ⟨g,hg,hg'⟩ => ⟨g,hg,(he g hg).mpr hg'⟩⟩

theorem compare {u : DNF} (hs : Flat r s.val) (ht : Flat s t.val) (hv : Flat s v.val)
    (h : ∀ q ∈ tests u, Ready r (fun i => read (ρ i) q)) :
    ∀ᶠ i in along, holds (input ρ s t i) u ↔ holds (input ρ s v i) u := by
  have he : ∀ᶠ i in along, ∀ p ∈ rows u, sgn (read (input ρ s t i) p) =
      sgn (read (input ρ s v i) p) := by
    apply (eventually_all_finite (rows u).finite_toSet).mpr
    intro p hp
    apply row_sign ht hv
    intro q hq
    exact row_ready hs (fun a ha => h _ (List.mem_flatMap.mpr
      ⟨p,hp,List.mem_flatMap.mpr ⟨q,hq,ha⟩⟩))
  exact he.mono fun _ hi => same_truth hi

end Stability.PowerBound
