module

public import Kondo.OmitWord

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

def Lab.core := H z.o z.J z.g z.u + z.B
def Lab.free := kinetic z.o z.J
def Lab.Z := trace (heat z.core z.T)
def Lab.Z₀ := trace (heat z.free z.T)
def Lab.mass := z.Z / z.Z₀

theorem Lab.core_symm : z.coreᵀ = z.core := by
  rw [core,transpose_add,H_trans _ _ _ _ z.hop,z.symm]

theorem Lab.free_symm : z.freeᵀ = z.free := kinetic_trans _ _ z.hop
theorem Lab.Z_pos : 0 < z.Z := Thermo.positive z.core_symm _
theorem Lab.Z₀_pos : 0 < z.Z₀ := Thermo.positive z.free_symm _
theorem Lab.mass_pos : 0 < z.mass := div_pos z.Z_pos z.Z₀_pos

theorem Lab.alternating (l : Pick V n) : Skew (z.value l) :=
  expand_skew (z.F n) id z.u (ticks V n) z.flip (attach l (z.obs n))

theorem Lab.vanish (hl : ¬ (l.map Prod.fst).Nodup) (W : List (Gas.Field (Slot V n))) :
    z.value l W = 0 := by
  have he : attach l (z.obs n) = 0 := by
    by_contra h
    exact hl (attach_nodup l h)
  rw [value,he,map_zero]
  rfl

end Chrono

end Reduction

end Kondo
