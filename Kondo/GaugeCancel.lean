module

public import Kondo.GaugeDiscrepancy
public import Kondo.GaugeMoment

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.DOS

variable {m n : ℕ} {dt T s t q δ l u g : ℝ}
  {E : Levels (oneBody (cubeJ m))}
  {C U : Place m n → Place m n → ℝ}
  {V P Q : Place m n → Poly (Place m n) (Marked m n)}
  {D : Cube m → Cube m → ℝ}
variable {p : GaugeMap (Fin n)} {b : GaugeMap (Cube m)}
  {e : GaugeMap (MeshBox m n)} {r : Bool}
open GaugeMap Conduct
variable {R : Matrix (MeshBox m n) (MeshBox m n) ℝ}

theorem Solved.cancel_at [NeZero n] (k : Solved dt C U (travelPrice dt s) q δ s V P Q)
    (h : SymmetricFlow E dt T P) (z : Detailed E n dt T)
    (hl : 0 < l) (o a : Bool) (f : Place m n → ℝ) :
    |((unmarked (cables P) * panes m n dt l) *ᵥ f) (o,(0,0),a)| ≤ δ/2^20*l*Real.sqrt (Real.sqrt s)/256*‖f‖ := by
  let i : Place m n := (o,(0,0),a)
  have hh := h.duplicate z o a (panes m n dt l *ᵥ f)
  rw [← mulVec_mulVec]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 2),← abs_mul,hh]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hd := k.level.pos
  have hs := k.level.scale
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (k.moment i)
    (show 0 ≤ 24*l*‖f‖ by positivity)).trans ?_)
  · rw [sum_mul]
    apply sum_le_sum
    intro j _
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (pane_inversion hl z.step f j) (abs_nonneg _)
  norm_num
  linarith only [show 0 ≤ δ/2^20*l*Real.sqrt (Real.sqrt s)*‖f‖ by positivity]

theorem Solved.cancel (k : Solved dt C U (travelPrice dt s) q δ s V P Q)
    (h : SymmetricFlow E dt T P) (z : Detailed E n dt T) (l : ℝ) (hl : 0 < l) :
    ‖unmarked (cables P) * panes m n dt l‖ ≤ δ/2^20*l*Real.sqrt (Real.sqrt s)/256 := by
  have hd := k.level.pos
  have hs := k.level.scale
  have : NeZero n := ⟨z.npos.ne'⟩
  apply Mesh.from_rows (by positivity)
  rintro ⟨o,⟨i,x⟩,a⟩
  rw [h.smooth_rows z hl o a i 0 x]
  exact row_by_vec (by positivity) (k.cancel_at h z hl o a)

end Reduction

end Kondo
