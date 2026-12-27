import Stability.Section05.PeriodPull

/-! # The fundamental matrix acts on the affine response plane

We use homogeneous coordinates (x,y,1). The final coordinate stays
equal to one. Composition of pieces therefore agrees with ordinary
matrix multiplication. -/
noncomputable section
namespace Stability.Period.Pull
open Matrix Set Law
open scoped Matrix.Norms.Operator

def fundamental (A : ℝ → Mat) : ℝ → Mat := by
  classical
  exact if h : ContinuousOn A Picard.I then (parallel_exists h).choose else 0

theorem fundamental_solves {A : ℝ → Mat} (h : ContinuousOn A Picard.I) :
    Parallel A (fundamental A) := by
  simp only [fundamental,h,↓reduceDIte]
  exact (parallel_exists h).choose_spec

def transport (T : ℝ → Law) := fundamental (fun t => mat (T t)) 1

def column (u : ℝ × ℝ) : Fin 3 → ℝ := ![u.1,u.2,1]

theorem injective : Function.Injective column := by
  intro u v he
  exact Prod.ext (congrFun he 0) (congrFun he 1)

variable {T : ℝ → Law}

theorem mat_continuous (h : Regular T) : ContinuousOn (fun t => mat (T t)) Law.segment := by
  let f := (Matrix.ofLinearEquiv (m := Fin 3) (n := Fin 3) (α := ℝ) ℝ).toContinuousLinearEquiv
  refine f.continuous.comp_continuousOn (f := fun t i j => mat (T t) i j) ?_
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;> simp only [mat,Matrix.of_apply] <;>
    first | exact h.a | exact h.b | exact h.c | exact h.a.neg | exact h.p | exact h.q |
      exact continuousOn_const

theorem solution_column (h : Regular T) (u : ℝ × ℝ) :
    ∃ v, Carries T u v ∧ column v = transport T *ᵥ column u := by
  let A := fun t => mat (T t)
  let U := fundamental A
  have hu : Parallel A U := fundamental_solves (mat_continuous h)
  let X (i : Fin 3) (t : ℝ) := (U t *ᵥ column u) i
  have h₀ (i : Fin 3) : X i 0 = column u i := by simp [X,hu.1]
  have hd (i : Fin 3) (t : ℝ) (ht : t ∈ Law.segment) :
      HasDerivAt (X i) ((A t *ᵥ (U t *ᵥ column u)) i) t := by
    let g : Mat →ₗ[ℝ] ℝ :=
      { toFun := fun C => (C *ᵥ column u) i
        map_add' := fun C D => by rw [add_mulVec]; rfl
        map_smul' := fun r C => by rw [smul_mulVec]; rfl }
    rw [mulVec_mulVec]
    exact g.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hu.2 t ht)
  have hz (t) (ht : t ∈ Law.segment) : X 2 t = 1 := by
    have he : X 2 0 = X 2 t := by
      apply Angle.endpoints ht.1
      intro s hs
      have hh := hd 2 s ⟨hs.1,hs.2.trans ht.2⟩
      simpa [A,mat,mulVec,dotProduct,Fin.sum_univ_succ] using hh
    rw [← he,h₀]
    rfl
  refine ⟨(X 0 1,X 1 1),⟨X 0,X 1,Prod.ext (h₀ 0) (h₀ 1),rfl,?_⟩,?_⟩
  · intro t ht
    constructor
    · convert! hd 0 t ht using 1
      have h₁ := hz t ht
      change _ = (A t *ᵥ (fun i => X i t)) 0
      simp [A,mat,mulVec,dotProduct,Fin.sum_univ_succ,h₁,row₁,lin₁,add_assoc]
    convert! hd 1 t ht using 1
    have h₁ := hz t ht
    change _ = (A t *ᵥ (fun i => X i t)) 1
    simp [A,mat,mulVec,dotProduct,Fin.sum_univ_succ,h₁,row₂,lin₂,sub_eq_add_neg,add_assoc]
  funext i
  fin_cases i
  · rfl
  · rfl
  exact (hz 1 (right_mem_Icc.mpr zero_le_one)).symm

theorem carries (h : Regular T) (u v : ℝ × ℝ) :
    Carries T u v ↔ column v = transport T *ᵥ column u := by
  obtain ⟨w,hw,he⟩ := solution_column h u
  obtain ⟨U,hU⟩ := h.affine
  rw [← he,injective.eq_iff,hU,(hU u w).mp hw]

def product : List (ℝ → Law) → Mat
  | [] => 1
  | T :: L => product L * transport T

theorem piecewise {L : List (ℝ → Law)} (h : ∀ T ∈ L, Regular T) (u v : ℝ × ℝ) :
    Piecewise L u v ↔ column v = product L *ᵥ column u := by
  induction L generalizing u with
  | nil => simp [Piecewise,product,injective.eq_iff]
  | cons T L ih =>
    obtain ⟨w,hw,he⟩ := solution_column (h _ (List.mem_cons_self ..)) u
    have hh := ih (fun T ht => h T (List.mem_cons_of_mem _ ht)) w
    rw [Piecewise,product,← mulVec_mulVec,← he,← hh]
    constructor
    · rintro ⟨z,hz,hl⟩
      have : z = w := injective (((carries (h _ (List.mem_cons_self ..)) u z).mp hz).trans he.symm)
      exact this ▸ hl
    exact fun hl => ⟨w,hw,hl⟩

end Stability.Period.Pull
