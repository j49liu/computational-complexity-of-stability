import Stability.Section03.LSSectionReturn

/-! The unperturbed radial component of the angular equation is at
most quadratic in the radial variable. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Stability.Pulses.Lie Real Set Rows

def Quadratic (f : ℝ → ℝ) := ∃ a b d : ℝ, ∀ x, f x = a*x^2 + b*x + d

theorem Quadratic.add {f g : ℝ → ℝ} (hf : Quadratic f) (hg : Quadratic g) :
    Quadratic (f+g) := by
  obtain ⟨a,b,d,hf⟩ := hf
  obtain ⟨a',b',d',hg⟩ := hg
  exact ⟨a+a',b+b',d+d',fun x => by rw [Pi.add_apply,hf,hg]; ring⟩

theorem Quadratic.mul {f : ℝ → ℝ} (hf : Quadratic f) (u : ℝ) :
    Quadratic (fun x => u * f x) := by
  obtain ⟨a,b,d,hf⟩ := hf
  exact ⟨u*a,u*b,u*d,fun x => by simp only [hf]; ring⟩

theorem Kind.quadratic (k : Kind) (φ : ℝ) : Quadratic (fun x => (k.field (x,φ)).1) := by
  cases k
  · exact ⟨0,0,1,fun x => by simp [field]⟩
  · exact ⟨0,1,0,fun x => by simp [field]⟩
  · exact ⟨1,0,0,fun x => by simp [field]⟩
  · exact ⟨0,0,Real.sin φ,fun x => by simp [field]⟩
  · exact ⟨0,0,Real.cos φ,fun x => by simp [field]⟩
  · exact ⟨0,0,0,fun x => by simp [field]⟩
  · exact ⟨0,0,0,fun x => by simp [field]⟩

theorem quadratic (w : List Letter) (H N e : ℕ) (t : Time) (θ φ : ℝ) :
    Quadratic (fun x => (driven w center H N ⟨e,t,(x,φ)⟩ θ 0).1) := by
  let f (i : Fin w.length) (x : ℝ) := (pulse w center H N ⟨e,t,(x,φ)⟩ θ i).1
  have hf (i : Fin w.length) : Quadratic (f i) :=
    (((w.get i).k.quadratic φ).mul ((w.get i).speed e t ((t:ℝ)^H)⁻¹)).mul
      (kernel t N (center i) θ)
  have he : (fun x => (driven w center H N ⟨e,t,(x,φ)⟩ θ 0).1) = ∑ i, f i := by
    funext x
    simp [f,driven,Prod.fst_sum]
  rw [he]
  exact Finset.sum_induction f Quadratic (fun _ _ => Quadratic.add)
    ⟨0,0,0,fun x => by simp⟩ (fun i _ => hf i)

end Stability.Pulses.Word
