module

public import Kondo.RillLine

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

theorem Lab.control (h : ∀ᶠ n in atTop, Clear z g (2*n)) (hg : 0 < g)
    (hv : |z.g| ≤ g) (j : V) (hs : z.S = atSite j locZ) (x y : V)
    (hb : |z.induced x y| ≤ 0.18) (t : Bool) :
    |corrLeg (gibbs z.core z.T false) z.o j t x y| ≤ 0.094*g := by
  have hp := z.physical h t x y
  have hq : |z.g/2 * sg (axis 2) t * z.induced x y| ≤ g/2 * 0.18 := by
    rw [abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
      show |sg (axis 2) t| = 1 by cases t <;> norm_num [sg,axis],mul_one]
    exact mul_le_mul (by gcongr) hb (abs_nonneg _) (by positivity)
  have ht := (abs_sub _ _).trans (add_le_add hp hq)
  rw [add_sub_cancel_right,Lab.two,hs] at ht
  exact ht.trans (by linarith only [hg])

def Lab.stationary (x y : V) := ∑ i, (∫ t in (0:ℝ)..1/z.T,
  wave z.E z.T x i t * wave z.E z.T y i (1/z.T-t)) * z.staticPair i

end Chrono

end Reduction

end Kondo
