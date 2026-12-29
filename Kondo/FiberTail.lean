module

public import Kondo.FiberPrice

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

variable {V : Type} [Fintype V] {n m r k : ℕ}
  {s t b a dt T q δ g u : ℝ} {R D A : StrandMat V n}
  {W : List (Strand V n)} {l : Pick V n} (z : Lab V)

theorem Lab.finite [Nonempty V] (hz : z.ready t r n) (hen : Even n)
    (ht : 0 < t) (hs : t ≤ s) {B : Matrix (Slot V n) (Slot V n) ℝ}
    (h : Focus (z.F n) R D (conduit B) s)
    (hb : ∀ i, Light (damp V (z.dt n)) (2048 * amp s) (mist B i))
    (l : Pick V n) (W : List (Strand V n)) (he : (-1:ℝ)^W.length = 1) :
    |spread (z.value l) (W.map (conduit B))| ≤
      2*z.mass * 2^l.length * (4096*amp s)^W.length := by
  rcases le_total (W.length+l.length) r with hr|hr
  · exact z.brief hz hen ht hs h hb he hr
  exact z.long_bound hz h hr

def terminalPrice (s : ℝ) := 8192*amp s

theorem Lab.external [Nonempty V] (hz : z.ready t r n) (hen : Even n)
    (ht : 0 < t) (hs : t ≤ s) {B : Matrix (Slot V n) (Slot V n) ℝ}
    (h : Focus (z.F n) R D (conduit B) s)
    (hb : ∀ i, Light (damp V (z.dt n)) (2048 * amp s) (mist B i))
    (l : Pick V n) (W : List (Strand V n)) (he : (-1:ℝ)^W.length = 1) :
    |unfoldWeight (z.seed n) (z.F n) R D id l W| ≤
      2*z.mass * 2^l.length * (terminalPrice s)^W.length := by
  rw [z.smooth_exact h.cross h.gap_add]
  have hm := z.mass_pos
  have hp := amp_pos h.small
  refine (mix_even _ _ ((spread_skew (z.alternating l)).map (conduit B)) he
    (m := 2*z.mass * 2^l.length) (r := 4096*amp s) (by positivity) (by positivity)
    (h.gap_pf z.flip) (fun w hw _ => z.finite hz hen ht hs h hb l w hw)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by unfold terminalPrice; linarith) _) (by positivity)

end Chrono

end Reduction

end Kondo
