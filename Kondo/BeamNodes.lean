module

public import Kondo.BeamList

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

open Kondo.Gas Kondo.Gas.Hub

variable {V : Type} [Fintype V] {o : V → ℕ} {n : ℕ} {k : Fin n}
  {l : Pick V n} {M : Set (Fin n)} {s : Finset (Fin n)} {L : List (Fin n)}
  {p w : Fin n → V → ℝ} {q : Fin n → Bool × Bool} {v : V → ℝ} {a b : ℝ}

variable {U : List (Beam V n)} {r : ℕ} (z : Lab V)

theorem product_nn {I : Type} {f : I → ℝ} (h : ∀ i, 0 ≤ f i) (W : List I) :
    0 ≤ (W.map f).prod := by
  induction W with
  | nil => exact zero_le_one
  | cons i W ih => exact mul_nonneg (h i) ih

theorem product_le {I : Type} {f g : I → ℝ} (h : ∀ i, 0 ≤ f i) (hf : ∀ i, f i ≤ g i)
    (W : List I) : (W.map f).prod ≤ (W.map g).prod := by
  induction W with
  | nil => exact le_rfl
  | cons i W ih =>
    exact mul_le_mul (hf i) ih (product_nn h W) ((h i).trans (hf i))

def Lab.allowance (r : ℕ) := z.fee * inflation V z.T 4 * 4^r

theorem Lab.allowance_pos (r : ℕ) : 0 < z.allowance r :=
  mul_pos (mul_pos z.fee_pos (inflation_pos ..)) (by positivity)

theorem Lab.gross (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 4)
    (l : Pick V n) (W : List (Strand V n → ℝ)) (hr : W.length ≤ r) :
    |spread (z.value l) W| ≤ z.allowance r * (W.map tax).prod := by
  apply spread_crude
  intro Y hy
  exact (z.rough hn hm l Y).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (hy.le.trans hr))
    (mul_nonneg z.fee_pos.le (inflation_pos ..).le))

end Chrono

end Reduction

end Kondo
