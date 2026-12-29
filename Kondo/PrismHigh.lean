module

public import Kondo.PrismBound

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

theorem square_sub (z : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1) :
    Mesh.Rows (dt • Matrix.of (stage E n dt T s)) (66*dt*s^2) := by
  have hh := secondary_cols z hs hl
  rw [stamp_flip] at hh
  have he : Mesh.Rows (stamp dt (screen (omega m n dt) s * centered E n dt T))
      (66*dt*s^2) := by
    intro i
    simpa only [Matrix.neg_apply,neg_sq] using hh i
  change Mesh.Rows (Matrix.of (weighted dt (stage E n dt T s))) _
  rw [stage_by_shutter z hs,← shutter_eq]
  have hp := z.step
  simpa only [one_pow,one_mul] using!
    left_square (conduit_schur (z.slice hs).2.1) he (by positivity)

theorem square_path (hr : schur R ≤ 1) (hd : Mesh.Rows (dt • D) a) (ha : 0 ≤ a) :
    Mesh.Rows (dt • (R*D*Rᵀ)) a := by
  have hh := (schur_sym R).le.trans hr
  have hx := right_square hh (left_square hr hd ha)
  simpa only [one_pow,one_mul,smul_mul_assoc,mul_smul_comm] using hx

end Chrono

end Reduction

end Kondo
