module

public import Kondo.FiberTri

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

theorem Lab.actual (l : Pick V n) (A : StrandMat V n) (W : List (Strand V n)) :
    expand Sum.inl (ticks V n) (z.dt n) z.g z.u 0 (joint (z.F n) A)
        (attach l (z.obs n)) (W.map Sum.inr) =
      spread (z.value l) (W.map A) := by
  rw [joint,z.smooth]
  exact Noise.mix_actual (fun w => spread (z.value l) (w.map A)) W

theorem Lab.large (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 22)
    (h : Focus (z.F n) R D A s) (l : Pick V n) (W : List (Strand V n)) :
    |spread (z.value l) (W.map A)| ≤ z.fee * inflation V z.T 22 * (22*amp s)^W.length := by
  obtain ⟨t⟩ := grid_tri z.E z.temp hn
  rw [← z.actual]
  apply z.limit_uniform hn hm (joint_flip z.flip A) _ l
  exact paid_vacuum (pow_nonneg (mul_nonneg (by norm_num) (amp_pos h.small).le) _)
    (fun X => h.joint_bound z.flip t X W)

end Chrono

end Reduction

end Kondo
