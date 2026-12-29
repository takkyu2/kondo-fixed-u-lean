module

public import Kondo.StepRate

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

theorem Lab.full_deriv : HasDerivAt z.fullStep (-z.core) 0 := by
  have he := z.empty_deriv.mul (Tied.piece_deriv (0:V → ℝ) z.g z.u 0)
  simp only [empty_zero, Tied.piece_zero,one_mul,mul_one] at he
  have hh := Tied.tangent_sum z.o z.J (0:V → ℝ) z.g z.u 0
  rw [zero_smul,sub_zero] at hh
  have hh' : -z.free - offset z.B z.u + ∑ i, Tied.tangent (0:V → ℝ) z.g z.u 0 i =
      -z.core := by
    unfold free core offset
    rw [sub_add_eq_add_sub,hh]
    abel
  rw [hh'] at he
  exact he

end Chrono

end Reduction

end Kondo
