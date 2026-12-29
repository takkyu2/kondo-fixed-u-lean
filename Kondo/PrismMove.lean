module

public import Kondo.PrismStart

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

variable {E : Levels (oneBody (cubeJ m))} {W : GridV m n} {L : GridR m n}
  {y : Lab (Cube m)}

theorem gate_first (z : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1) :
    Gate dt s (Matrix.of (start E n dt T)) (Matrix.of (identityRow _))
      (Matrix.of (stage E n dt T s)) := by
  let _ : NeZero n := ⟨z.npos.ne'⟩
  have he : (Matrix.of (identityRow (Place m n))) = 1 :=
    Matrix.ext fun _ _ => Matrix.one_apply.symm
  rw [he]
  have hd := uv_split E n dt T s
  change Division _ _ _ (Matrix.of (identityRow (Place m n))) at hd
  rw [he] at hd
  exact gate_begin hs hd (stamp_schur z.step (z.moment hs hl).1)

def gated (E : Levels (oneBody (cubeJ m))) (dt T s : ℝ) (L : GridR m n) :=
  Gate dt s (Matrix.of (start E n dt T)) (Matrix.of L) (Matrix.of (stage E n dt T s))

theorem gate_step (z : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1)
    (h : gated E dt T s L) :
    gated E dt T (descend s) (mult L (shutter m n dt s)) := by
  have ht : descend s ≤ s := by unfold descend;linarith
  have hc := stamp_schur z.step (z.interval hs hl (descend_pos hs) ht).1
  have hu := conduit_schur (z.slice hs).2.1
  exact Gate.next h hs hu (grid_split z hs (descend s)) hc

end Chrono

end Reduction

end Kondo
