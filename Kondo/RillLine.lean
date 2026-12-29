module

public import Kondo.RillAtom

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

open Kondo.Gas

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u s t dt : ℝ} {j i : V}
  {m n : ℕ} {k : Fin n} (L : Levels A)

variable {E : Levels (oneBody J)} (z : Lab V) {x y : V} {l : Fin n}

open MeasureTheory

theorem Lab.diag (j : V) (hs : z.S = atSite j locZ) (i : V) :
    z.two false i i - z.two true i i = 2 * crossed (gibbs z.core z.T false) i j := by
  have hh (t : Bool) : z.two t i i = occupationSpin (gibbs z.core z.T false) i j t := by
    rw [← line_product _ z.o,corr_eq,Lab.two,hs]
    rfl
  rw [hh,hh,cross_eq]

theorem Lab.longitudinal (h : ∀ᶠ n in atTop, Clear z g (2*n))
    (j : V) (hs : z.S = atSite j locZ) (i : V) :
    |crossed (gibbs z.core z.T false) i j + z.g/2*z.induced i i| ≤ g/2^78 := by
  have h₁ := abs_le.mp (z.physical h false i i)
  have h₂ := abs_le.mp (z.physical h true i i)
  simp [sg,axis] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,z.diag j hs i]

end Chrono

end Reduction

end Kondo
