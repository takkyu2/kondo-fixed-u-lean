module

public import Kondo.JettyProjection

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

set_option exponentiation.threshold 2048

theorem level₂_amp : (2048 * amp level₂)^2 ≤ 1/2^173 ∧ (9*amp level₂)^2 ≤ 1/2^187 := by
  constructor
  · rw [mul_pow,amp_sq level₂_ok.1]
    norm_num [level₂]
  rw [mul_pow,amp_sq level₂_ok.1]
  norm_num [level₂]

def Lab.quiet (n : ℕ) :=
  MildRow (z.dt n) z.g z.u 4 ∧ z.small 5 n (damp V (z.dt n)) ≤ z.mass/2^187

theorem Lab.quiet_late : ∀ᶠ n in atTop, z.quiet n := by
  have hp := z.mass_pos
  filter_upwards [z.mild (by norm_num : (1:ℝ) ≤ 4),
    (z.small_limit 5 z.damp_limit).eventually
      (gt_mem_nhds (by positivity : (0:ℝ) < z.mass/2^187))] with n hm hn
  exact ⟨hm,le_of_lt hn⟩

structure Shade (z : Lab V) (P : Pane V n) : Prop where
  high : Pass (z.dt n) level₂ (Matrix.of (z.F n)) P
  bare : Cells (P * Matrix.of (z.F n)) (1/2^187)
  mixed : ∀ l : Pick V n, l.length ≤ 2 → Cells (P * z.pairs l * Pᵀ) (z.mass/2^172)
  four : ∀ (d : Token (Slot V n)) i j k l, |spread (z.value [d]) [P i,P j,P k,P l]| ≤ z.mass

end Chrono

end Reduction

end Kondo
