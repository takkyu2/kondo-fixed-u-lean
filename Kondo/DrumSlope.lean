module

public import Kondo.DrumSplit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Slab

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u : ℝ} {i j : V} {d t : Bool}
  {k n : ℕ} {F ω : Op V →ₗ[ℝ] ℝ} {x : Gas.Field V} {W U : List (Gas.Field V)}

set_option exponentiation.threshold 2048 in
theorem fixed_slope (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hd : ∀ i, J i i = 0) (hw : ∀ i, ∑ l, |J i l| ≤ 6)
    (hg : 0 < g) (hl : g ≤ 1/2^250) (hu : 0 ≤ u) (hv : u ≤ 1/2^253)
    (ha : 0 ≤ a) (ha' : a ≤ 1/1400)
    (hs : MixedControl ω o (0.094*g)) (h : Measured ω o j (2^51*g)) (i : V) :
    |ω (slab (H o J g u) o a i * atSite j locZ) -
      ((1-a*u/4)*crossed ω i j + (a*g/8)*zz ω i j)| ≤ 11.5*g*a^2 := by
  obtain ⟨hp,hf⟩ := Rep.fee hg (by positivity : 0 ≤ g/8) le_rfl ha ha'
  have hb : 2*6 + (3*g/4+u/2) ≤ 12.1 := by linarith only [hl,hv]
  exact (cold_slope ho hj hd hw hg hu hv hb ha hp hs h i).trans hf

end Chrono

end Reduction

end Kondo
