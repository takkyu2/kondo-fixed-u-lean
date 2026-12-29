module

public import Kondo.BeamCrude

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

variable {δ d : ℝ} {x : Fog V n} {Y : List (Fog V n)}

theorem sum_hits {a b c : ℝ} {H : Fin n → ℝ} (hd : 0 ≤ δ)
    (hx : Light δ d x) (hs : s.card ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hit : ∀ k ∈ s, |H k| ≤ c * rent (singleTime x k))
    (skip : ∀ k ∉ s, |H k| ≤ a * volume (singleTime x k) + b * rent (singleTime x k)) :
    |∑ k, H k| ≤ a*d + b + r*(c*δ) := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (s := univ) (g := fun k =>
    a * volume (singleTime x k) + b * rent (singleTime x k) +
      if k ∈ s then c*δ else 0) ?_).trans ?_)
  · intro k _
    split
    · rename_i hk
      exact ((hit k hk).trans (mul_le_mul_of_nonneg_left (hx.peak k) hc)).trans
        (le_add_of_nonneg_left (add_nonneg (mul_nonneg ha (volume_nn _))
          (mul_nonneg hb (rent_nn _))))
    · rename_i hk
      rw [add_zero]; exact skip k hk
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← sum_filter,show univ.filter (· ∈ s) = s by ext; simp,sum_const,nsmul_eq_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx.price ha)
    (mul_le_of_le_one_right hb hx.total))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (mul_nonneg hc hd))

end Chrono

end Reduction

end Kondo
