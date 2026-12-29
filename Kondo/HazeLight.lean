module

public import Kondo.HazePeak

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

variable {I V : Type} [Fintype I] [Fintype V] {A B Z : Matrix I I ℝ}
  {a b c d e dt s t T : ℝ} {m n : ℕ} {E : Levels (oneBody (cubeJ m))}

theorem packets_comm (hd : 0 < dt) (ha : Aᵀ = A) (hb : B*A = A*B) :
    Matrix.of (Reduction.packet dt B) * conduit A =
      conduit A * Matrix.of (Reduction.packet dt B) := by
  have h := stamp_comm ha hb dt
  rw [stamp_scale,smul_mul_assoc,mul_smul_comm] at h
  exact smul_right_injective _ hd.ne' h

theorem screen_pair (hs : 0 < s) (ht : 0 < t) :
    Commute (screen (omega m n dt) s) (screen (omega m n dt) t) := by
  have h : Commute (Mesh.cut (omega m n dt) s) (Mesh.cut (omega m n dt) t) :=
    (om_peak m n dt).filters hs ht
  exact (h.mul_left h).mul_right (h.mul_left h)

theorem screen_base (q : Detailed E n dt T) (hs : 0 < s) :
    Commute (centered E n dt T) (screen (omega m n dt) s) :=
  screen_comm (actual_comm q.temp q.step q.exact_dt hs E)

theorem pass_stage (q : Detailed E n dt T) (hs : 0 < s) (ht : 0 < t) :
    Commute (Matrix.of (stage E n dt T s)) (shutter m n dt t) := by
  have h := screen_pair (m := m) (n := n) (dt := dt) hs ht
  exact packets_comm q.step (screen_sym (om_sym ..) _) (h.mul_left
    (h.mul_left (screen_base q ht))).eq

theorem blurred_stage (q : Detailed E n dt T) (hs : 0 < s) :
    Matrix.of (start E n dt T) * conduit (blur m n dt s) =
      Matrix.of (stage E n dt T s) := by
  have h := screen_base q hs
  have ha : (blur m n dt s)ᵀ = blur m n dt s := by
    rw [blur,transpose_mul,(q.slice hs).1]
  unfold start stage softBand
  rw [unstamp q.step ha (h.mul_right h).eq,blur,mul_assoc]

end Chrono

end Reduction

end Kondo
