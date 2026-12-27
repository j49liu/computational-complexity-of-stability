import Stability.AppendixA.Copy

/-!
# Cleaning a computation on a fixed tuple of words

The list of distinct ports designates the input and output stacks. Other
stacks in the same bank are working storage. The ordinary algorithm may
leave arbitrary data in them at success.
-/

namespace Stability.Logical

variable {I A H Q : Type}

def blank : I → List (Option A) := fun _ => [none]

def size (o : List I) (x : I → List A) : ℕ :=
  (o.map fun i => (x i).length).sum

def Matches (o : List I) (z : I → List (Option A)) (x : I → List A) : Prop :=
  ∀ i ∈ o, z i = word (x i)

variable [DecidableEq I]

def data (o : List I) (x : I → List A) : I → List (Option A) :=
  fun i => if i ∈ o then word (x i) else [none]

theorem matches_data (o : List I) (x : I → List A) : Matches o (data o x) x :=
  fun _ h => by simp [data,h]

def cost (o : List I) (x : I → List A) := 5 * (size o x + o.length)

/-- One copy subroutine per port. The extra idle step in each iteration
joins the preceding exit to the next entrance. -/
theorem copies [Fintype A] (H : Type) (b : Bool) (o : List I) (ho : o.Nodup) :
    ∃ (S : Type) (_ : Fintype S) (c : Block S (Slot I) (Option A) H),
      ∀ (z : I → List (Option A)) (x : I → List A), Matches o z x →
        ∀ t l, c.Executes (cost o x) (pack b z blank t,l) (pack b z (data o x) t,l) := by
  induction o with
  | nil =>
    let c : Block Unit (Slot I) (Option A) H :=
      ⟨fun _ _ _ => False, (), (), by simp, by simp, by simp [Local], by simp [Local,Rev]⟩
    refine ⟨Unit,inferInstance,c,fun _ _ _ _ _ => ?_⟩
    exact Run.nil
  | cons i o ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp ho
    obtain ⟨S,hS,c,hc⟩ := ih hn
    refine ⟨S ⊕ Copy.State A,inferInstance,c.seq (Copy.block b i),fun z x h t l => ?_⟩
    have e : Function.update (data o x) i (word (x i)) = data (i::o) x := by
      funext j
      by_cases hji : j = i
      · subst j; simp [data]
      · simp [data,hji]
    have u := hc z x (fun j hj => h j (List.mem_cons_of_mem i hj)) t l
    have v := Copy.execute b i z (data o x) t l (h i (by simp)) (by simp [data,hi])
    rw [e] at v
    rw [show cost (i::o) x = 5*(x i).length+4+1+cost o x by
      simp [cost,size]; omega]
    exact u.seq v

namespace Algorithm

variable (f : Algorithm Q I (Option A))

/-- Success includes the promised output at every designated port. -/
def Computes (o : List I) (x y : I → List A) (n : ℕ) : Prop :=
  ∃ z, Run f.edge n f.start (data o x,[]) f.stop z ∧ Matches o z.1 y

/-- The run returns to the initial contents of every stack except for
the output in the spare bank. -/
theorem clean [Fintype A] [Fintype Q] [Fintype I]
    (b : Bool) (code : Token Q I (Option A) ↪ H) (o : List I) (ho : o.Nodup) :
    ∃ (S : Type) (_ : Fintype S) (c : Block S (Slot I) (Option A) H),
      (∀ x y n, f.Computes o x y n →
        c.Executes (4*n + cost o y + 2) (pack b (data o x) blank [],[])
          (pack b (data o x) (data o y) [],[])) ∧
      (∀ x n z, c.Executes n (pack b (data o x) blank [],[]) z →
        ∃ m w, Run f.edge m f.start (data o x,[]) f.stop w) := by
  obtain ⟨S,hS,k,hk⟩ := copies (A := A) H b o ho
  let d := f.logged b code
  refine ⟨_,inferInstanceAs (Fintype ((Control Q I (Option A) ⊕ S) ⊕ Control Q I (Option A))),
    (d.seq k).seq d.reverse,?_,?_⟩
  · rintro x y n ⟨z,hz,h⟩
    obtain ⟨l,hl⟩ := log_run b code hz []
    have u : d.Executes (2*n) (pack b (data o x) blank [],[]) (pack b z.1 blank [],l) :=
      hl blank []
    have v : d.Executes (2*n) (pack b (data o x) (data o y) [],[])
        (pack b z.1 (data o y) [],l) := hl (data o y) []
    rw [show 4*n + cost o y + 2 = 2*n+1+(cost o y+1+2*n) by omega]
    exact (u.seq (hk _ y h [] l)).seq v.reverse
  · intro x n z hz
    obtain ⟨_,_,hl⟩ := hz.first
    obtain ⟨_,_,hu⟩ := hl.first
    obtain ⟨m,hm⟩ := unlog (f := f) (b := b) (code := code) hu
    simp only [read,pack_get] at hm
    exact ⟨_,_,hm⟩

end Algorithm

/-- Transfer through a copy followed by an inverse copy. The two banks
exchange roles and every auxiliary stack returns to its initial value. -/
theorem transfer [Fintype A] (H : Type) (o : List I) (ho : o.Nodup) :
    ∃ (S : Type) (_ : Fintype S) (c : Block S (Slot I) (Option A) H),
      ∀ (x : I → List A), c.Executes (2 * cost o x + 1) (pack false blank (data o x) [],[])
        (pack false (data o x) blank [],[]) := by
  obtain ⟨S,hS,d,hd⟩ := copies (A := A) H true o ho
  obtain ⟨T,hT,k,hk⟩ := copies (A := A) H false o ho
  refine ⟨S ⊕ T,inferInstance,d.seq k.reverse,fun x => ?_⟩
  have h := hd _ _ (matches_data o x) [] []
  rw [show true = !false from rfl,pack_flip,pack_flip] at h
  rw [show 2 * cost o x + 1 = cost o x + 1 + cost o x by omega]
  exact h.seq (hk _ _ (matches_data o x) [] []).reverse

end Stability.Logical
