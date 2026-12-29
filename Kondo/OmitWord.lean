module

public import Kondo.OmitRate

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

theorem Lab.flip (x y : Gas.Field (Slot V n)) : z.F n y x = -z.F n x y :=
  grid_skew _ _ _ _ _

theorem Lab.limit_uniform {I : Type} {T' : Gas.Field (Slot V n) → I} {C : I → I → ℝ}
    {L : List I} (hn : 0 < n) (r : MildRow (z.dt n) z.g z.u p) (hc : ∀ i j, C j i = -C i j)
    (h : Uniform T' L p d (Gas.vacuum C)) (l : Pick V n) :
    |expand T' (ticks V n) (z.dt n) z.g z.u 0 C (attach l (z.obs n)) L| ≤
      z.fee * inflation V z.T p * d := by
  have he := (h.expansion r hc (ticks V n)).2 (z.paid hn l) []
  simp only [List.map_nil,List.nil_append,List.length_nil,pow_zero,mul_one] at he
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (inflate V p z.temp hn) h.1) (z.paid hn l).pos)

theorem Lab.rough (hn : 0 < n) (r : MildRow (z.dt n) z.g z.u 4)
    (l : Pick V n) (W : List (Gas.Field (Slot V n))) :
    |z.value l W| ≤ z.fee * inflation V z.T 4 * 4^W.length := by
  apply z.limit_uniform hn r (z.flip) _ l
  apply paid_vacuum (by positivity)
  intro w
  rw [List.map_id,mul_comm,← pow_add,← List.length_append]
  exact grid_bound z.E z.temp hn _

end Chrono

end Reduction

end Kondo
