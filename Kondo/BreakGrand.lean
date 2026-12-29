module

public import Kondo.BreakRatio

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Impulse

variable {κ : ℝ}

open Kondo.Gas Kondo.DOS

variable {m n : ℕ} {o : Cube m → ℕ} {w : Cube m → ℝ}
  {g u T a : ℝ} {E : Levels (oneBody (cubeJ m))}

set_option exponentiation.threshold 650

theorem compare (d : FixedRange g u) (hc : Curie.Accuracy g T κ)
    (hw : ∀ i, |w i| ≤ 1) (ha : 0 < a) (hl : a ≤ 2^23*g)
    (z : Detailed E (n+1) (rowStep T (n+1)) T) (i : Cube m)
    (h₁ : val (selectModes (to_free E)) w g u T a n (emptyPacket _) ≠ 0)
    (h₀ : val (selectModes (to_free E)) w g u T 0 n (emptyPacket _) ≠ 0) :
    |reading (selectModes (to_free E)) w g u T a n i - reading (selectModes (to_free E)) w g u T 0 n i - a*w i/4| ≤
      a*(a + κ*g^2/T) := by
  have ht := z.temp
  have hz : spike w 0 n = 0 := by ext x; simp [spike]
  simp only [reading,val] at h₁ h₀ ⊢
  rw [← sub_div]
  simp only [hz,← Tied.contact_grid ht z.npos] at h₁ h₀ ⊢
  have hs := Curie.grid_general d hc z (tick_surface _ _) (by positivity : 0 < a*T)
    (mul_le_mul_of_nonneg_right hl ht.le) i (spike_bound hw ha ht n)
    (spike_contrast w ha ht n i) rfl rfl h₁ h₀
  rwa [show a*T*w i/(4*T) = a*w i/4 by field_simp,add_div,mul_div_cancel_right₀ _ ht.ne'] at hs

end Impulse

end Reduction

end Kondo
