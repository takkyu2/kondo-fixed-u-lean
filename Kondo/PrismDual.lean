module

public import Kondo.PrismPass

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

theorem gate_blur (z : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1) :
    Pass dt s (Matrix.of (start E n dt T)) (conduit (blur m n dt s)) := by
  have he : (Matrix.of (identityRow (Place m n))) = 1 :=
    Matrix.ext fun _ _ => Matrix.one_apply.symm
  have hh := (gate_first z hs hl).high
  rw [he,one_mul,transpose_one,mul_one] at hh
  have hp : conduit (blur m n dt s) * Matrix.of (start E n dt T) =
      Matrix.of (stage E n dt T s) := by
    have ha : (blur m n dt s)ᵀ = blur m n dt s := by
      rw [blur,transpose_mul,(z.slice hs).1]
    have hc := screen_base z hs
    rw [← blurred_stage z hs]
    exact (packets_comm z.step ha (hc.mul_right hc).eq).symm
  refine ⟨conduit_schur (blur_schur z hs),?_,?_⟩
  · rw [hp];exact hh
  rw [hp]
  exact square_sub z hs hl

theorem beam_blur (z : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1) (i : Place m n) :
    Light (damp (Cube m) dt) (2048*amp s) (mist (blur m n dt s) i) := by
  let _ : NeZero n := ⟨z.npos.ne'⟩
  simpa only [one_mul] using blur_lit z hs hl schur_one.le i

end Chrono

end Reduction

end Kondo
