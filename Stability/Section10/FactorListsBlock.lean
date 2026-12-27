import Stability.Section02.Polynomial

/-! # Splitting the coordinates of a product of sparse fields

The first planar pair stays in place. The extra coordinates carry
the remaining variables of the first field, those of the second
field, and finally the planar pair of the second field. -/
noncomputable section
namespace Stability.Factor
open Plane Pad Power Euler Scalar Numeric Rates

variable {n m : ℕ}

def split (n m : ℕ) : Space (n+(m+2)) ≃L[ℝ] Space n × Space m :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x =>
        ((x.1,fun i => x.2 (Fin.castAdd (m+2) i)),
         (fun i => x.2 (Fin.natAdd n (Fin.natAdd m i)),
          fun i => x.2 (Fin.natAdd n (Fin.castAdd 2 i))))
      invFun := fun y => (y.1.1,Fin.append y.1.2 (Fin.append y.2.2 y.2.1))
      left_inv := by
        intro x
        refine Prod.ext rfl (funext fun i => ?_)
        refine Fin.addCases ?_ ?_ i
        · intro j
          simp
        · intro j
          refine Fin.addCases ?_ ?_ j <;> intro k <;> simp
      right_inv := by
        intro y
        simp only [Fin.append_left,Fin.append_right]
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def leftExp (m : ℕ) (k : Multi n) : Multi (n+(m+2)) :=
  (k.1,Fin.append k.2 (fun _ => 0))

def rightExp (n : ℕ) (k : Multi m) : Multi (n+(m+2)) :=
  ((0,0),Fin.append (fun _ => 0) (Fin.append k.2 ![k.1.1,k.1.2]))

def leftVec (m : ℕ) (v : VectorCode n) : VectorCode (n+(m+2)) :=
  (v.1,Fin.append v.2 (fun _ => natQ 0))

def rightVec (n : ℕ) (v : VectorCode m) : VectorCode (n+(m+2)) :=
  ((Poly.zeroVec 0).1,Fin.append (fun _ => natQ 0)
    (Fin.append v.2 ![(Net.unpack v.1).1,(Net.unpack v.1).2]))

theorem left_inj (n m : ℕ) : Function.Injective (leftExp (n := n) m) := by
  intro x y h
  have hz := congrArg Prod.fst h
  refine Prod.ext hz (funext fun i => ?_)
  simpa [leftExp] using congrFun (congrArg Prod.snd h) (Fin.castAdd (m+2) i)

theorem right_inj (n m : ℕ) : Function.Injective (rightExp (m := m) n) := by
  intro x y h
  have he (i : Fin 2) := congrFun (congrArg Prod.snd h) (Fin.natAdd n (Fin.natAdd m i))
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
  · simpa [rightExp] using he 0
  · simpa [rightExp] using he 1
  · simpa [rightExp] using congrFun (congrArg Prod.snd h) (Fin.natAdd n (Fin.castAdd 2 i))

@[simp] theorem left_degree (m : ℕ) (k : Multi n) : degree (leftExp m k) = degree k := by
  simp [degree,leftExp,Fin.sum_univ_add]

@[simp] theorem right_degree (n : ℕ) (k : Multi m) : degree (rightExp n k) = degree k := by
  simp [degree,rightExp,Fin.sum_univ_add,Fin.sum_univ_two,add_comm]

@[simp] theorem left_monomial (x : Space (n+(m+2))) (k : Multi n) :
    monomial x (leftExp m k) = monomial (split n m x).1 k := by
  change _ = monomial (x.1,fun i : Fin n => x.2 (Fin.castAdd (m+2) i)) k
  simp [monomial,leftExp,Fin.prod_univ_add]

@[simp] theorem right_monomial (x : Space (n+(m+2))) (k : Multi m) :
    monomial x (rightExp n k) = monomial (split n m x).2 k := by
  change _ = monomial (fun i => x.2 (Fin.natAdd n (Fin.natAdd m i)),
    fun i : Fin m => x.2 (Fin.natAdd n (Fin.castAdd 2 i))) k
  simp [monomial,rightExp,Fin.prod_univ_add,Fin.prod_univ_two,mul_comm]

@[simp] theorem split_left (m : ℕ) (v : VectorCode n) :
    split n m (Power.read (leftVec m v)) = (Power.read v,0) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · change val ((leftVec m v).2 (Fin.castAdd (m+2) i)) = val (v.2 i)
    simp [leftVec]
  · change val ((leftVec m v).2 (Fin.natAdd n (Fin.natAdd m i))) = 0
    simp [leftVec]
  · change val ((leftVec m v).2 (Fin.natAdd n (Fin.castAdd 2 i))) = 0
    simp [leftVec]

@[simp] theorem split_right (n : ℕ) (v : VectorCode m) :
    split n m (Power.read (rightVec n v)) = (0,Power.read v) := by
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · have hz := congrArg Prod.fst (Poly.read_zero (n := 0))
    exact hz
  · change val ((rightVec n v).2 (Fin.castAdd (m+2) i)) = 0
    simp [rightVec]
  · change val ((rightVec n v).2 (Fin.natAdd n (Fin.natAdd m i))) = Net.pt v.1 i
    fin_cases i <;> simp [rightVec,Net.pt]
  · change val ((rightVec n v).2 (Fin.natAdd n (Fin.castAdd 2 i))) = val (v.2 i)
    simp [rightVec]

end Stability.Factor

