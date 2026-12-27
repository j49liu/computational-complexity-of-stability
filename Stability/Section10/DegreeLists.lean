import Stability.Section01.PowerPadding

/-! # Padding rational polynomial lists to a prescribed exact degree

Two new coordinates satisfy x' = -10 x and y' = -10 y - x^d. Only
the newest component has the extra monomial, so its coefficient in that
component cannot cancel even when the original degree equals d. -/
noncomputable section
namespace Stability.DegreePad
open Plane Pad Power

variable {n d e : ℕ}

/-- The newest coordinate is at index zero. The monomial uses index one. -/
def extend (d : ℕ) (l : Poly.Table n) : Poly.Table (n+2) :=
  (Padding.expo (PowerPadding.variablePower n d),PowerPadding.minusOne (n+1)) ::
    Padding.extend (Padding.extend l)

def index (n d e : ℕ) : ℕ := Poly.encode (extend d (Poly.decode n e))

private theorem pad_pr (n : ℕ) : Primrec (Padding.extend (n := n)) := by
  have hm : Primrec (fun l : Poly.Table n => l.map Padding.term) :=
    Primrec.list_map (g := fun _ p => Padding.term p) .id ((Padding.term_pr n).comp .snd).to₂
  exact Primrec.list_cons.comp (.const _) hm

theorem extend_pr (n d : ℕ) : Primrec (extend (n := n) d) :=
  Primrec.list_cons.comp (.const _) ((pad_pr (n+1)).comp (pad_pr n))

theorem index_pr (n d : ℕ) : Primrec (index n d) :=
  (Poly.encode_pr _).comp ((extend_pr n d).comp (Poly.decode_pr n))

theorem conjugate (n d e : ℕ) (x : Space (n+2)) :
    Padding.split (n+1) (Poly.field (n+2) (index n d e) x) =
      (Poly.eval (Padding.extend (Poly.decode n e)) (Padding.split (n+1) x).1,
        fun _ : Fin 1 => -10 * x.2 0 - (x.2 (Fin.succ 0))^d) := by
  rw [Poly.field,index,Poly.decode_encode,extend]
  change Padding.split (n+1)
    (monomial x (Padding.expo (PowerPadding.variablePower n d)) •
      Power.read (PowerPadding.minusOne (n+1)) +
        Poly.eval (Padding.extend (Padding.extend (Poly.decode n e))) x) = _
  rw [map_add,map_smul,Padding.expo_monomial,PowerPadding.monomial_power,
    PowerPadding.coefficient,Padding.conjugate]
  refine Prod.ext (by simp [Pad.field]) (funext fun i => ?_)
  change (x.2 (Fin.succ 0))^d * (-1) + -10 * x.2 0 = -10 * x.2 0 - (x.2 (Fin.succ 0))^d
  ring

theorem zero (hd : 0 < d) (h : Poly.field n e 0 = 0) :
    Poly.field (n+2) (index n d e) 0 = 0 := by
  apply (Padding.split (n+1)).injective
  rw [conjugate,map_zero]
  refine Prod.ext ?_ ?_
  · change Poly.eval (Padding.extend (Poly.decode n e)) 0 = 0
    apply (Padding.split n).injective
    rw [Padding.conjugate,map_zero]
    refine Prod.ext h (funext fun i => ?_)
    change (-10 : ℝ) * 0 = 0
    ring
  funext i
  change (-10 : ℝ) * 0 - 0^d = 0
  rw [zero_pow hd.ne']
  ring

@[simp] theorem top (l : Poly.Table n) (d : ℕ) :
    (Padding.split (n+1) (Power.read (Poly.coeff (extend d l)
      (Padding.expo (PowerPadding.variablePower n d))))).2 0 = -1 := by
  let k := PowerPadding.variablePower n d
  have he : Power.unit 0 ≠ Padding.expo k := by
    intro h
    have ho := congrFun (congrArg Prod.snd h) 0
    simp [Power.unit,Padding.expo] at ho
  have hs : Poly.coeff (extend d l) (Padding.expo k) =
      Poly.plus (PowerPadding.minusOne (n+1))
        (Poly.coeff ((Padding.extend l).map Padding.term) (Padding.expo k)) := by
    change Poly.coeff ((Padding.expo k,PowerPadding.minusOne (n+1)) ::
        (Power.unit 0,Padding.sink (n+1)) :: (Padding.extend l).map Padding.term)
      (Padding.expo k) = _
    simp [Poly.coeff,he]
  rw [hs,Poly.read_plus,map_add,PowerPadding.coefficient,Padding.coeff_map]
  simp

theorem exact_degree {l : Poly.Table n} (hd : 2 ≤ d) (h : Poly.ExactDegree 2 l) :
    Poly.ExactDegree d (extend d l) := by
  have hu := Padding.degree_exact (by decide : 1 < 2)
    (Padding.degree_exact (by decide : 1 < 2) h)
  constructor
  · intro k hk
    have he : Padding.expo (PowerPadding.variablePower n d) ≠ k := by
      intro he
      rw [← he,Padding.expo_degree,PowerPadding.degree_power] at hk
      exact hk.false
    have hs : Poly.coeff (extend d l) k =
        Poly.coeff (Padding.extend (Padding.extend l)) k := by simp [extend,Poly.coeff,he]
    rw [hs]
    exact hu.1 k (hd.trans_lt hk)
  refine ⟨Padding.expo (PowerPadding.variablePower n d),by simp,?_⟩
  intro he
  have ht := top l d
  rw [he,map_zero] at ht
  norm_num at ht

theorem valid (hd : 2 ≤ d) (h : Poly.Domain n 2 e) :
    Poly.Domain (n+2) d (index n d e) := by
  refine ⟨zero (by omega) h.1,?_⟩
  rw [index,Poly.decode_encode]
  exact exact_degree hd h.2

end Stability.DegreePad
