import Stability.Section06.PeriodChart

/-! # Rational interpolation with explicit quotients

Pair the constraints in a binary tree. At each node a signed target
is imposed modulo each child factor. The two quotients at the node
have the same nonvanishing denominator as the interpolant itself.
This supplies regular expressions even on the cuts. -/
noncomputable section
namespace Stability.Period.Routing

def Sep (a b : ℝ) := 0 < a^2 + b^2
theorem sep_iff (a b : ℝ) : Sep a b ↔ a ≠ 0 ∨ b ≠ 0 := by
  unfold Sep
  constructor
  · contrapose!
    rintro ⟨rfl,rfl⟩
    norm_num
  rintro (h|h) <;> positivity

def interpolate (a b x y t : ℝ) := (b^2*x+a^2*y)/(a^2+b^2) + a*b*t
def left (a b x y t : ℝ) := a*(y-x)/(a^2+b^2) + b*t
def right (a b x y t : ℝ) := b*(x-y)/(a^2+b^2) + a*t

variable {a b : ℝ}
theorem Sep.left_eq (h : Sep a b) (x y t : ℝ) :
    interpolate a b x y t - x = a * left a b x y t := by
  unfold interpolate left
  unfold Sep at h
  field_simp
  ring

theorem Sep.right_eq (h : Sep a b) (x y t : ℝ) :
    interpolate a b x y t - y = b * right a b x y t := by
  unfold interpolate right
  unfold Sep at h
  field_simp
  ring

/-- Nested interpolation. First impose the two signed targets and
then impose divisibility by a third polynomial. -/
def fit (a b c x y t : ℝ) := interpolate (a*b) c (interpolate a b x y 0) 0 t
def fitL (a b c x y t : ℝ) := left a b x y 0 +
  b * left (a*b) c (interpolate a b x y 0) 0 t
def fitR (a b c x y t : ℝ) := right a b x y 0 +
  a * left (a*b) c (interpolate a b x y 0) 0 t
def fitD (a b c x y t : ℝ) := right (a*b) c (interpolate a b x y 0) 0 t

theorem fit_eq {c : ℝ} (h : Sep a b) (g : Sep (a*b) c) (x y t : ℝ) :
    fit a b c x y t - x = a * fitL a b c x y t ∧
    fit a b c x y t - y = b * fitR a b c x y t ∧
    fit a b c x y t = c * fitD a b c x y t := by
  unfold fit fitL fitR fitD
  refine ⟨?_,?_,?_⟩
  · linear_combination h.left_eq x y 0 + g.left_eq (interpolate a b x y 0) 0 t
  · linear_combination h.right_eq x y 0 + g.left_eq (interpolate a b x y 0) 0 t
  simpa using g.right_eq (interpolate a b x y 0) 0 t

/-- If w=a*x=b*y, compute w/(ab) without dividing by a or b. -/
def both (a b x y : ℝ) := (a*y+b*x)/(a^2+b^2)

theorem Sep.both_eq (h : Sep a b) {w x y : ℝ} (hx : w = a*x) (hy : w = b*y) :
    w = (a*b)*both a b x y := by
  unfold both Sep at *
  field_simp
  linear_combination a^2*hy + b^2*hx

/-- If L*N=f*M then N/f can be evaluated even where f vanishes. -/
def cancel (L f N M : ℝ) := (L*M+f*N)/(L^2+f^2)

theorem cancel_eq {L f N M : ℝ} (h : Sep L f) (he : L*N = f*M) :
    N = f * cancel L f N M := by
  unfold cancel
  unfold Sep at h
  field_simp
  linear_combination L*he

/-- The signed square constraints give a quotient of the difference
of squares without requiring a nonzero signed target. -/
def signed (a b x : ℝ) := interpolate (a^2) (b^2) x (-x) 0

def sqQuot (a b x k : ℝ) :=
  (left (a^2) (b^2) x (-x) 0 + b^2*k) *
  (right (a^2) (b^2) x (-x) 0 + a^2*k)

theorem sqQuot_eq {L x k : ℝ} (h : Sep (a^2) (b^2))
    (hl : L-signed a b x = (a*b)^2*k) :
    L^2-x^2 = (a*b)^2*sqQuot a b x k := by
  unfold signed at hl
  have hp : L-x = a^2*(left (a^2) (b^2) x (-x) 0 + b^2*k) := by
    linear_combination hl + h.left_eq x (-x) 0
  have hm : L+x = b^2*(right (a^2) (b^2) x (-x) 0 + a^2*k) := by
    linear_combination hl + h.right_eq x (-x) 0
  rw [sq_sub_sq,hp,hm,sqQuot]
  ring

end Stability.Period.Routing
