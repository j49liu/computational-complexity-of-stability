import Stability.Section09.PrintRows
import Stability.Section10.ExactDegrees
import Stability.Section08.HomogeneousDegree

/-! # Permuting block coordinates into the sparse polynomial decoder -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Plane Pad Power Scalar Numeric Stability.Endpoint.Code
namespace Lists
variable {n : ℕ}

open Moments.Polynomial (original rows euclid original_rows Leading)
variable [Fintype ι]

def perm (u : ι ≃ Fin n) : Vec (Fin n) ≃L[ℝ] Vec ι :=
  (LinearEquiv.funCongrLeft ℝ ℝ u).toContinuousLinearEquiv

theorem size_perm (u : ι ≃ Fin n) (x : Vec (Fin n)) : size (perm u x) = ‖euclid x‖^2 := by
  rw [size_sum,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  exact u.sum_comp (fun i => x i ^ 2)

def Rep (u : ι ≃ Fin n) (l : Field n) (f : Vec ι → Vec ι) :=
  ∀ x, perm u (original (system l) x) = f (perm u x)

omit [Fintype ι] in
theorem emit {N H : ℕ} (C : Setup N H) (u : ι ≃ Fin n)
    {f : ℝ → ℝ → Vec ι → Vec ι} (h : VForm (withInputs f)) :
    ∃ g : ℕ → Field n, Primrec g ∧ ∀ e, Rep u (g e) (f e (C.β e)) := by
  obtain ⟨g,hg,he⟩ := print_field C u h
  refine ⟨g,hg,fun e x => ?_⟩
  funext i
  have hi := he e x (u i)
  rw [u.symm_apply_apply] at hi
  exact hi

def combine (p q : Field n) : Field n := fun i => p i ++ q i

theorem combine_pr (n : ℕ) : Primrec₂ (combine (n := n)) := by
  exact (tuple_pr fun i => Primrec.list_append.comp (Primrec.fin_app.comp .fst (.const i))
    (Primrec.fin_app.comp .snd (.const i))).to₂

theorem system_add (p q : Field n) (i : Fin n) :
    system (combine p q) i = system p i + system q i := append _ _

theorem original_add (p q : Field n) (x : Vec (Fin n)) :
    original (system (combine p q)) x = original (system p) x + original (system q) x := by
  funext i
  simp only [original,system_add,map_add,Pi.add_apply]

omit [Fintype ι] in
theorem Rep.add {u : ι ≃ Fin n} {p q : Field n} {f g : Vec ι → Vec ι}
    (h : Rep u p f) (k : Rep u q g) : Rep u (combine p q) (fun x => f x + g x) := by
  intro x
  rw [original_add,map_add,h x,k x]

def index (l : Endpoint.Code.Field (n+2)) := Poly.encode (toTable l)

theorem rows_index (l : Endpoint.Code.Field (n+2)) : rows n (index l) = system l := by
  rw [rows,index,Poly.decode_encode,system_toTable]

def coords (u : ι ≃ Fin (n+2)) :=
  (sep n).symm.toContinuousLinearEquiv.trans (perm u)

namespace Rep
variable {u : ι ≃ Fin (n+2)} {l : Endpoint.Code.Field (n+2)} {f : Vec ι → Vec ι} (h : Rep u l f)
include h

omit [Fintype ι] in
theorem eq (x : Space n) : coords u (Poly.field n (index l) x) = f (coords u x) := by
  change perm u ((sep n).symm _) = _
  rw [original_rows,rows_index]
  exact h _

theorem transfer : DegreePad.Preserves (Poly.field n (index l)) f :=
  DegreePad.Preserves.linear (coords u) h.eq

omit [Fintype ι] in
theorem vanishes (hz : f 0 = 0) : Poly.field n (index l) 0 = 0 := by
  apply (coords u).injective
  rw [h.eq,map_zero,hz]

theorem jet (hj : HasFDerivAt (𝕜 := ℝ) f 0 0) :
    HasFDerivAt (𝕜 := ℝ) (Poly.field n (index l)) 0 0 := by
  let L := coords u
  have he : HasFDerivAt (𝕜 := ℝ) f 0 (L 0) := by rwa [map_zero]
  have hd := L.symm.toContinuousLinearMap.hasFDerivAt.comp (0 : Space n)
    (he.comp (0 : Space n) L.toContinuousLinearMap.hasFDerivAt)
  have hs : Poly.field n (index l) = L.symm ∘ f ∘ L := by
    funext x
    apply L.injective
    rw [h.eq,Function.comp_apply,L.apply_symm_apply]
    rfl
  rw [hs]
  simpa using! hd

end Rep

end Lists

end Stability.Reward
