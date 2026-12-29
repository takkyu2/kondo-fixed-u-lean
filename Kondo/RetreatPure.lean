module

public import Kondo.RetreatMarked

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

variable {m n r : ℕ} {dt s t q δ g u T b : ℝ} {E : Levels (oneBody (cubeJ m))}
  {V P Q : GridV m n} {R : GridR m n} {W : GridWeight m n}
  {y : Lab (Cube m)}

theorem Data.close (h : Data y E q δ n)
    (p : March E (y.dt n) y.T q δ y.g y.u s V R)
    (hs : 16 ≤ q*s) (hl : q*s ≤ 2^20) : Secure y E q s R := by
  have hp := p.feed.1.1.scale
  have hm := y.mass_pos
  obtain ⟨r,hr⟩ := h.bound
  apply Safe.stop (term_pos hp).le (by positivity) (ratio_stop h.account hp hl)
  intro m X hx
  have hq := h.account
  exact lab_terminal y h.modes h.detail p hr h.even (by positivity)
    ((div_le_iff₀ hq).mpr (by rw [mul_comm]; exact hs)) m X (even_power hx)

theorem advance_march (p : March E dt T q δ g u s V R)
    (he : Continue E dt T q δ s V P Q)
    (hh : Feed E dt T q δ (descend s) (push (shutter m n dt s) Q)) :
    March E dt T q δ g u (descend s) (push (shutter m n dt s) Q)
      (mult R (shutter m n dt s)) :=
  ⟨hh,fun A a b => b _ _ _ _ _ p.feed he (p.steps A a b)⟩

end Chrono

end Reduction

end Kondo
