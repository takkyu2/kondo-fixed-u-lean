module

public import Kondo.FieldSpin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

variable {V : Type} [Fintype V] {g u T : ℝ}

theorem reflection_field (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u h : ℝ) :
    SemiconjBy (reflection V) (H o J g u - h • M η) (H o J g u - (-h) • M η) := by
  rw [SemiconjBy,mul_sub,sub_mul,reflection_H,neg_smul,mul_smul_comm,
    reflection_M,neg_mul,neg_mul,smul_neg,smul_mul_assoc]

theorem reflected_heat {A B : Op V} (h : SemiconjBy (reflection V) A B) (T : ℝ) :
    trace (heat A T) = trace (heat B T) := by
  have h1 : reflection V * heat A T = heat B T * reflection V :=
    (h.smul_right (-1/T)).exp_right
  calc
    _ = trace (reflection V * (reflection V * heat A T)) := by
      rw [← Matrix.mul_assoc,reflection_square,one_mul]
    _ = _ := by rw [h1,trace_mul_comm,Matrix.mul_assoc,reflection_square,mul_one]

theorem density_even (m : ℕ) (g u T h : ℝ) :
    density g u T h m = density g u T (-h) m := by
  rw [density,density,Thermo.free,Thermo.free,magnetic,magnetic,
    reflected_heat (reflection_field _ _ _ _ _ _)]

theorem bulk_even (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (h : ℝ) :
    freeBulk g u T h = freeBulk g u T (-h) := by
  rw [bulk_eq hg hu ht,bulk_eq hg hu ht]
  have he : density g u T h = density g u T (-h) := funext fun m => density_even m g u T h
  exact tendsto_nhds_unique (limit_law ht g u h) (he.symm ▸ limit_law ht g u (-h))

end Tiling

end Kondo
