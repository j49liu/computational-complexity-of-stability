import Stability.AppendixA.UnaryPrimrec

/-! # Partial primitive recursive functions on one unary port

The last pop is the success test. On a rejected input the output register
has only its bottom marker, so no complete execution passes the test. -/
namespace Stability.Unary
open Logical Logical.Algorithm Counter

def ports (m : ℕ) : List (Fin (m+1)) := [0]
def input (m n : ℕ) : Fin (m+1) → List Unit := fun _ => unary n

theorem input_store (m n : ℕ) :
    (data (ports m) (input m n), ([] : List Empty)) = store (m+1) (loaded n) := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases h : i = 0
  · simp [data,ports,input,store,loaded,h]
  simp [data,ports,store,loaded,h,word,unary]

theorem loaded_cap (n : ℕ) : Capped (loaded n) n := by
  intro i; simp only [loaded]; split <;> omega

def Accepts (f : ℕ → Option ℕ) (φ : Budget) {Q : Type} {m : ℕ} (a : Algo Q (m+1)) :=
  (∀ x k z, a.Runs k (store (m+1) (loaded x)) z → ∃ y, f x = some y) ∧
  ∀ x y, f x = some y → ∃ k ≤ φ.val x, a.Computes (ports m) (input m x) (input m y) k

theorem partial_algorithm {f : ℕ → Option ℕ} (hf : Primrec f) :
    ∃ B : ℕ, ∃ φ : Budget, ∀ m ≥ B, ∃ (Q : Type) (_ : Fintype Q) (a : Algo Q (m+1)),
      Accepts f φ a := by
  have h : Primrec (fun v : Vec 1 => Encodable.encode (f v.head)) :=
    Primrec.encode.comp (hf.comp .vector_head)
  obtain ⟨F,hF,he,_⟩ := timed_computes_prim h 1 0 (fun _ => 0) (by decide) (fun _ => by decide)
  have he' (x : ℕ) : F (loaded x) 0 = Encodable.encode (f x) := by
    simp [he,inputs,loaded]
  obtain ⟨B,φ,hF⟩ := hF
  refine ⟨B,φ.plus3,fun m hm => ?_⟩
  obtain ⟨Q,hQ,a,ha⟩ := hF (m+1) (by omega)
  let b : Algo Bool (m+1) := single (.pop 0 (some ()))
  refine ⟨Q ⊕ Bool,inferInstance,a.seq b,?_,?_⟩
  · intro x k z hz
    obtain ⟨_,t,_,hr⟩ := ha _ _ (loaded_cap x)
    obtain ⟨u,v,w,hu,hv⟩ := hz.unseq
    obtain ⟨_,rfl⟩ := Run.unique_end a.branch a.last hu hr
    cases hfx : f x with
    | some y => exact ⟨y,rfl⟩
    | none =>
      have h₀ : F (loaded x) 0 = 0 := by rw [he',hfx]; rfl
      have heq : store (m+1) (F (loaded x)) = (put z.1 0 (some ()),z.2) := hv.acts
      have hh := congrFun (congrArg Prod.fst heq) 0
      simp [store,h₀,word,unary] at hh
  · intro x y hxy
    obtain ⟨_,t,ht,hr⟩ := ha _ _ (loaded_cap x)
    have h₀ : F (loaded x) 0 = y+1 := by rw [he',hxy]; rfl
    have hb : b.Runs 1 (store (m+1) (F (loaded x))) (store (m+1) (down 0 (F (loaded x)))) :=
      Runs.single (pop_eq _ (Nat.zero_lt_succ m) (by omega))
    refine ⟨1+1+t,by rw [Budget.plus3_val]; omega,store (m+1) (down 0 (F (loaded x))),?_,?_⟩
    · rw [input_store]
      exact hr.seq hb
    · intro i hi
      obtain rfl : i = 0 := by simpa [ports] using hi
      simp [store,down_same,input,h₀]

def start (m : ℕ) (H : Type) (x : ℕ) : Mem (Slot (Fin (m+1))) (Option Unit) H :=
  initial (ports m) (input m x)

theorem start_cells (m : ℕ) (H : Type) (x : ℕ) :
    cells (start m H x) ≤ Fintype.card (Slot (Fin (m+1))) * (x+1) := by
  have h (i : Slot (Fin (m+1))) : ((start m H x).1 i).length ≤ x+1 := by
    cases i with
    | temp => simp [start,initial,Logical.pack]
    | bank b j =>
      cases b
      · simp [start,initial,Logical.pack,data,ports,input,unary,word]
        split <;> simp
      · simp [start,initial,Logical.pack,blank]
  unfold cells
  simpa only [start,initial,List.length_nil,add_zero,Finset.sum_const,Finset.card_univ,
    smul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)

theorem cost_input (m n : ℕ) : cost (ports m) (input m n) = 5*(n+1) := by
  simp [cost,size,ports,input,unary]

end Stability.Unary
