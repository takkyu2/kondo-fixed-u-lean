module

public import Kondo.PrismBank
public import Kondo.CliffPlain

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

variable {I : Type} [Fintype I] {A B C D F G R U P H : Matrix I I ℝ}
  {i j : I} {s t u g q δ T dt a b p r : ℝ} {m n : ℕ}

variable {V : Type} [Fintype V] {l : Pick V n} (z : Lab V)

variable {g' u' c : ℝ} {x w : Strand V n} {a₀ : Dir}

structure Clear (z : Lab V) (g : ℝ) (n : ℕ) : Prop where
  pos : 0 < g
  weak : g ≤ 1/2^250
  coupling : |z.g| ≤ g
  fixed : |z.u| ≤ 1/2^253
  count : 0 < n
  even : Even n
  safe : Safe (pin g) 1 (2*z.mass) 512 (z.value (n := n))
  one : ∃ P : Pane V n, Shade z P
  mid : ∃ P : Pane V n, Middle z g P
  two : ∃ P : Pane V n, Pass (z.dt n) level₁ (Matrix.of (z.F n)) P ∧
    Cells (P * z.pairs (n:=n) [] * Pᵀ) (z.mass*g/2^82)
  tiny : |z.value (n:=n) [] []| ≤ z.mass*g/2^110

theorem Lab.free_cells (hn : 0 < n) : Cells (Matrix.of (z.F n)) 16 := by
  exact fun i j => (z.free_unit hn i j).trans (by norm_num)

theorem Lab.tiny_late (hg : 0 < g) (hm : gibbs z.core z.T false z.S = 0) :
    ∀ᶠ n in atTop, |z.value (n:=n) [] []| ≤ z.mass*g/2^110 := by
  have ht := z.no_limit.abs
  rw [hm,mul_zero,abs_zero] at ht
  have hb := z.mass_pos
  exact (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < z.mass*g/2^110))).mono
    fun _ h => le_of_lt h

end Chrono

end Reduction

end Kondo
