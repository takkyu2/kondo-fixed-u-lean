module

public import Kondo.StepCount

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

open scoped Matrix.Norms.Elementwise in
theorem cap_trace (h : Cap A a) : |trace A| ≤ Fintype.card (Kondo.Config V)*a := by
  have hh := (Matrix.norm_le_iff h.1).mp h.sup_norm
  rw [trace]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => by simpa [Real.norm_eq_abs] using hh i i

def Lab.rebate (r n : ℕ) :=
  (Fintype.card (Kondo.Config V):ℝ) *
    (Real.exp ((1/z.T)*z.grow n) * z.global n r) / z.Z₀

theorem Lab.rebate_limit (r : ℕ) : Tendsto (z.rebate r) atTop (𝓝 0) := by
  have hg := (z.cheap_limit.const_mul (1/z.T)).add
    ((z.limit.mul_const (r:ℝ)).mul z.rare_limit)
  have he := ((z.grow_limit.const_mul (1/z.T)).rexp.mul hg).const_mul
    (Fintype.card (Kondo.Config V):ℝ)
  simpa only [zero_mul,mul_zero,add_zero,zero_div] using! he.div_const z.Z₀

end Chrono

end Reduction

end Kondo
