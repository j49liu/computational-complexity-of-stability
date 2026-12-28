import Stability.AppendixD.Arithmetic.Coefficients
import Stability.AppendixD.Arithmetic.Finite
import Stability.AppendixD.Arithmetic.Infinite

/-! The two Fourier tests of Appendix D. We use the same polynomial
for both tests. Forgetting the row partition gives the first finiteness
problem. An auxiliary power of the clock in the phase construction
keeps the error of the linear approximation to sine below the precision
needed for polynomial evaluation. -/
namespace Stability.Isolation.Arithmetic

/-- Lemma D.2. Both families have fixed finite spectra over ℚ[i].
Apply `Spectral.coded` to either spectral
field to print the grouped coefficients by primitive recursion. -/
theorem tests : ∃ B G, Tests B G := by
  obtain ⟨m,P,hp⟩ := representation
  obtain ⟨Q,r,hq⟩ := homogenize P
  obtain ⟨C,_,d,hl⟩ := hq.polynomial.polynomial_lipschitz
  let N := d + 3
  have hN : d+3 ≤ N := le_rfl
  obtain ⟨hb,hg⟩ := spectral_tests hq (N := N) (by omega)
  exact ⟨B Q N,G Q N,hb,hg,
    fun e _ ht => B_nonneg Q N e ht,
    fun e _ ht => G_upper Q N e ht,
    fun _ => B_finite hp hq hl hN,
    fun _ => B_infinite hp hq hl hN,
    fun _ hf _ => G_rows hp hq hl hN hf,
    fun _ => G_row hp hq hl hN⟩

end Stability.Isolation.Arithmetic
