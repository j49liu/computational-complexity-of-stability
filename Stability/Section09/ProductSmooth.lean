import Stability.Section09.Product

/-! # Parameters and normal components of the four-block field -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

abbrev Inputs (ι : Type) := Option (Option ι)
def withInputs (f : ℝ → ℝ → Vec ι → Vec κ) (u : Vec (Inputs ι)) :=
  f (u none) (u (some none)) (body (body u))

theorem attach_smooth [Fintype ι] (e : ℝ) :
    ContDiff ℝ 1 (fun x : Vec ι => cap e x) := by
  apply contDiff_pi.mpr
  rintro (_ | i)
  · exact contDiff_const
  · exact contDiff_apply _ _ _

theorem slice_smooth [Fintype ι] [Fintype κ] {f : ℝ → ℝ → Vec ι → Vec κ}
    (hf : VForm (withInputs f)) (e b : ℝ) : ContDiff ℝ 1 (f e b) :=
  hf.contDiff.comp ((attach_smooth e).comp (attach_smooth b))

theorem base_prod [Fintype ι] (y : Cap ι) (p : Vec ι) :
    prod y (baseRate y p) = (1 - size y) * (y none * prod (body y) p) := by
  rw [prod_cap,baseRate,size_cap]
  simp only [top_cap,body_cap,prod_smul,prod_sub,size]
  ring

theorem acc_prod [Fintype ι] (u : Cap ι) (g : Vec ι) :
    prod u (accRate u g) = (1 - size u) * prod (body u) g := by
  rw [prod_cap,accRate,size_cap]
  simp only [top_cap,body_cap,prod_smul,prod_sub,size]
  ring

namespace Setup
variable {N H : ℕ} (C : Setup N H)

theorem z_inputs : VForm (withInputs C.Z) :=
  C.z_form (Form.var none) (Form.var (some none)) VForm.id.drop.drop

theorem smooth (e b : ℝ) : ContDiff ℝ 1 (C.Z e b) := slice_smooth C.z_inputs e b

theorem p_cont (e : ℝ) : Continuous (C.P e) := by
  have hf : VForm (withInputs (fun e _ => C.P e)) := C.p_form (Form.var none) VForm.id.drop.drop
  exact (slice_smooth hf e 0).continuous

theorem g_cont (b : ℝ) : Continuous (C.G b) := by
  have hf : VForm (withInputs (fun _ b => C.G b)) :=
    C.g_form (Form.var (some none)) VForm.id.drop.drop
  exact (slice_smooth hf 0 b).continuous

def normal (e b : ℝ) (i : Slot) (v : State N H) :=
  match i with
  | .a | .b => 0
  | .y => piece v .y none * prod (body (piece v .y)) (C.P e v)
  | .u => prod (body (piece v .u)) (C.G b v)

theorem prod_z (e b : ℝ) (v : State N H) (i : Slot) :
    prod (piece v i) (piece (C.Z e b v) i) = (1-size (piece v i)) * C.normal e b i v := by
  cases i
  · change prod (piece v .a) (0:Pair) = _ * 0
    simp [prod]
  · change prod (piece v .b) (0:Pair) = _ * 0
    simp [prod]
  · exact base_prod _ _
  · exact acc_prod _ _

theorem tangent (e b : ℝ) {x : State N H} (h : OnProduct x) (i : Slot) :
    prod (piece x i) (piece (C.Z e b x) i) = 0 := by rw [C.prod_z,h i,sub_self,zero_mul]

theorem normal_cont (e b : ℝ) (i : Slot) : Continuous (C.normal e b i) := by
  have hp := C.p_cont e
  have hg := C.g_cont b
  cases i <;> unfold normal <;> simp only [prod,body,piece] <;> fun_prop

end Setup
end Stability.Reward
