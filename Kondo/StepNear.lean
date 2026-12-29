module

public import Kondo.StepForce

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

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied Event

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B S Y : Op V} {T g u dt : ℝ} {n : ℕ} {k : Fin n}
  {R : Fin n → Option (Gas.Field V)} {D : Fin n → Op V} {M : Set (Fin n)}
  {E : Levels (oneBody J)} {L : List (Fin n)} {b : Gas.Config (Slot V n) Mark}

variable {l : Pick V n} {ω : Op V →ₗ[ℝ] ℝ}

variable {a p d : ℝ} {C : Gas.Field (Slot V n) → Gas.Field (Slot V n) → ℝ}
  {W : List (Gas.Field (Slot V n))} {f : Obs (Slot V n)}

variable (z : Lab V)

def Lab.correct (l : Pick V n) (R : Script V n) :=
  runTime z.core (z.dt n) (z.play l R)

theorem Lab.back_near (hn : 0 < n) (hr : Fits R M) (hl : Masked l M)
    {r : ℕ} (h : M.toFinset.card ≤ r) :
    Cap (z.forced M l R - z.correct l R) (Real.exp ((1/z.T)*z.grow n) * z.global n r) := by
  have hx := z.pretend_cost hn M l R
  have hy : ∀ k, Cap (z.trueStep (z.dt n) * z.play l R k) (z.tariff n) :=
    fun k => by simpa only [mul_one] using! (z.true_cost hn).mul (z.play_cap l R k)
  have hh := back_diff (z.tariff_one hn) hx hy (z.pretend_diff hn M l R) (List.finRange n)
  rw [List.length_finRange,tariff,← Real.exp_nat_mul,← mul_assoc,
    show (n:ℝ)*z.dt n = 1/z.T from step_exact _ hn] at hh
  rw [z.pretend_eq hr hl]
  exact hh.mono (mul_le_mul_of_nonneg_left (z.total hn h) (Real.exp_pos _).le)

theorem Lab.trace_near (hn : 0 < n) (hr : Fits R M) (hl : Masked l M)
    {r : ℕ} (h : M.toFinset.card ≤ r) :
    |trace (z.forced M l R * z.S) / z.Z₀ - trace (z.correct l R * z.S) / z.Z₀| ≤
      z.rebate r n := by
  have ha := (z.back_near hn hr hl h).mul z.unit
  rw [mul_one,sub_mul] at ha
  rw [← sub_div,← trace_sub,abs_div,abs_of_pos z.Z₀_pos]
  exact div_le_div_of_nonneg_right (cap_trace ha) z.Z₀_pos.le

end Chrono

end Reduction

end Kondo
