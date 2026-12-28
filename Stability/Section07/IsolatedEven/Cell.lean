import Stability.Section07.IsolatedEven.Mesh
import Stability.Section07.IsolatedEven.Octahedron
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Signed coordinate simplices and a labeling of the punctured space -/

namespace Stability.EvenLS
noncomputable section
open Finset Metric Set

abbrev Vec (ι : Type) := ι → ℝ

variable {ι : Type} [Fintype ι]

def shell (ι : Type) [Fintype ι] := {x : Vec ι | ∑ i, |x i| = 1}

def cell (l : List (Label ι)) := {x : Vec ι | x ∈ shell ι ∧
    ∀ i, ((i,true) ∉ l → x i ≤ 0) ∧ ((i,false) ∉ l → 0 ≤ x i)}

theorem shell_bound {x : Vec ι} (hx : x ∈ shell ι) : ‖x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [Real.norm_eq_abs, ← (show ∑ j, |x j| = 1 from hx)]
  exact Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (mem_univ i)

theorem shell_ne {x : Vec ι} (hx : x ∈ shell ι) : x ≠ 0 := by
  rintro rfl
  simp [shell] at hx

theorem shell_compact : IsCompact (shell ι) := by
  refine (isCompact_closedBall (0 : Vec ι) 1).of_isClosed_subset
    (isClosed_eq (f := fun x : Vec ι => ∑ i, |x i|) (by fun_prop) continuous_const) ?_
  exact fun x hx => mem_closedBall_zero_iff.mpr (shell_bound hx)

omit [Fintype ι] in
theorem no_flip {l : List (Label ι)} (hl : (l.map Prod.fst).Nodup)
    {u : Label ι} (hu : u ∈ l) : flip u ∉ l := by
  intro hv
  have h : u = flip u := List.inj_on_of_nodup_map hl hu hv rfl
  have : u.2 = !u.2 := congrArg Prod.snd h
  cases hb : u.2 <;> simp [hb] at this

theorem cell_convex {l : List (Label ι)} (hl : (l.map Prod.fst).Nodup) : Convex ℝ (cell l) := by
  rintro x ⟨hx,px⟩ y ⟨hy,py⟩ a b ha hb hab
  constructor
  · change ∑ i, |a * x i + b * y i| = 1
    have hh (i : ι) : |a * x i + b * y i| = a * |x i| + b * |y i| := by
      by_cases hp : (i,true) ∈ l
      · have hn : (i,false) ∉ l := no_flip hl hp
        rw [abs_of_nonneg ((px i).2 hn), abs_of_nonneg ((py i).2 hn),
          abs_of_nonneg (add_nonneg (mul_nonneg ha ((px i).2 hn))
            (mul_nonneg hb ((py i).2 hn)))]
      rw [abs_of_nonpos ((px i).1 hp), abs_of_nonpos ((py i).1 hp),
        abs_of_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha ((px i).1 hp))
          (mul_nonpos_of_nonneg_of_nonpos hb ((py i).1 hp)))]
      ring
    simp only [hh, Finset.sum_add_distrib,← Finset.mul_sum,
      show ∑ i, |x i| = 1 from hx, show ∑ i, |y i| = 1 from hy, mul_one,hab]
  · exact fun i => ⟨fun h => add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha ((px i).1 h))
        (mul_nonpos_of_nonneg_of_nonpos hb ((py i).1 h)),
      fun h => add_nonneg (mul_nonneg ha ((px i).2 h)) (mul_nonneg hb ((py i).2 h))⟩

variable [DecidableEq ι]

def vertex (v : Label ι) : Vec ι := fun i => if i = v.1 then if v.2 then 1 else -1 else 0

omit [Fintype ι] in
theorem vertex_flip (v : Label ι) : vertex (flip v) = -vertex v := by
  ext i
  cases hb : v.2 <;> by_cases h : i = v.1 <;> simp [vertex,flip,h,hb]

theorem vertex_mem {l : List (Label ι)} {u : Label ι} (h : u ∈ l) : vertex u ∈ cell l := by
  rcases u with ⟨j,b⟩
  constructor
  · change ∑ i, |vertex (j,b) i| = 1
    rw [Finset.sum_eq_single_of_mem _ (mem_univ j)]
    · cases b <;> simp [vertex]
    · intro i _ hne
      simp [vertex,hne]
  · intro i
    by_cases hij : i = j
    · subst i
      cases b <;> simp_all [vertex]
    · simp [vertex,hij]

theorem vertex_mesh (l : List (Label ι)) : mesh (l.map vertex) 2 := by
  intro x hx y hy
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
  apply (dist_le_norm_add_norm _ _).trans
  linarith [shell_bound (vertex_mem hv).1,shell_bound (vertex_mem hw).1]

variable [Nonempty ι]

omit [DecidableEq ι] in
def arg (x : Vec ι) : ι := (Finset.exists_max_image univ (fun i => |x i|) univ_nonempty).choose

def tag (x : Vec ι) : Label ι := (arg x, decide (0 < x (arg x)))

omit [DecidableEq ι] in
theorem tag_max (x : Vec ι) : ‖x‖ ≤ |x (tag x).1| := by
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (Finset.exists_max_image univ (fun i => |x i|) univ_nonempty).choose_spec.2 i
    (mem_univ _)

omit [DecidableEq ι] in
theorem tag_mem {l : List (Label ι)} {x : Vec ι} (h : x ∈ cell l) : tag x ∈ l := by
  by_contra hn
  have hp : 0 < |x (arg x)| := lt_of_lt_of_le (norm_pos_iff.mpr (shell_ne h.1)) (tag_max x)
  by_cases he : 0 < x (arg x)
  · have hw : (arg x,true) ∉ l := by simpa [tag,he] using hn
    exact he.not_ge ((h.2 _).1 hw)
  have hw : (arg x,false) ∉ l := by simpa [tag,he] using hn
  have := le_antisymm (le_of_not_gt he) ((h.2 _).2 hw)
  simp [this] at hp

omit [DecidableEq ι] in
theorem tag_ne_flip {x y : Vec ι} (h : dist x y < ‖x‖) : flip (tag x) ≠ tag y := by
  intro he
  have hi : arg x = arg y := congrArg Prod.fst he
  have hs : (!decide (0 < x (arg x))) = decide (0 < y (arg y)) := congrArg Prod.snd he
  rw [← hi] at hs
  have hm : |x (arg x) - y (arg x)| < |x (arg x)| := by
    rw [dist_eq_norm] at h
    exact lt_of_le_of_lt (norm_le_pi_norm (x-y) (arg x)) (h.trans_le (tag_max x))
  by_cases hx : 0 < x (arg x)
  · have hy : 0 < y (arg x) := by
      rw [abs_of_pos hx,abs_lt] at hm
      linarith
    simp [hx,hy] at hs
  · have hy : ¬0 < y (arg x) := by
      rw [abs_of_nonpos (le_of_not_gt hx),abs_lt] at hm
      linarith
    simp [hx,hy] at hs

end
end Stability.EvenLS
