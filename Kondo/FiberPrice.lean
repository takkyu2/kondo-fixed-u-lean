module

public import Kondo.FiberLarge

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

theorem smaller_price (ht : 0 < t) (hs : t ≤ s) (hu : s ≤ 1) (hk : k ≤ r) :
    amp t ^ r ≤ (2048*amp s)^k := by
  have ha := amp_pos ht
  have hb : amp t ≤ 1 := by simpa [amp] using amp_mono ht (hs.trans hu)
  exact (pow_le_pow_of_le_one ha.le hb hk).trans
    (pow_le_pow_left₀ ha.le ((amp_mono ht hs).trans
      (le_mul_of_one_le_left (amp_pos (ht.trans_le hs)).le (by norm_num))) _)

theorem Lab.brief [Nonempty V] (hz : z.ready t r n) (hen : Even n)
    (ht : 0 < t) (hs : t ≤ s) {B : Matrix (Slot V n) (Slot V n) ℝ}
    (h : Focus (z.F n) R D (conduit B) s)
    (hb : ∀ i, Light (damp V (z.dt n)) (2048 * amp s) (mist B i))
    (he : (-1:ℝ)^W.length = 1) (hr : W.length + l.length ≤ r) :
    |spread (z.value l) (W.map (conduit B))| ≤
      2*z.mass * 2^l.length * (4096*amp s)^W.length := by
  have hp := amp_pos h.small
  have hm := z.mass_pos
  have ha := z.short_rows hz.1 hz.2.2.1 hen (damp_nn ..) (by positivity) hb he hr
  have hw := hz.2.2.2.2.trans (mul_le_mul_of_nonneg_left
    (smaller_price ht hs h.unit (k := W.length) (by omega)) hm.le)
  refine ha.trans ((add_le_add le_rfl hw).trans ?_)
  rw [← two_mul,← mul_assoc]
  exact mul_le_mul (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)

end Chrono

end Reduction

end Kondo
