module

public import Kondo.FluctTrial

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Fluct

open OrderingField Thermo Reduction.SectorField Tiling

variable {V : Type} [Fintype V] {A B D : Op V} {c : Bool} {T : ℝ}

theorem reflect_charge : reflectSpin * charge = charge * reflectSpin := by
  simp +decide [reflectSpin,charge,mul_add,add_mul,mul_sub,sub_mul,E_mul]
  abel

theorem reflect_select (V : Type) [Fintype V] (c : Bool) :
    selectQ V c * reflection V = reflection V * selectQ V c := by
  apply select_comm
  simp only [totalQ,Finset.mul_sum,Finset.sum_mul,reflection_site _ reflect_charge]

theorem odd (o : V → ℕ) (J : V → V → ℝ) (g u T : ℝ) (c : Bool)
    (X : Op V) (hx : reflection V * X = -X * reflection V) :
    gibbs (H o J g u) T c X = 0 := by
  let A := H o J g u
  let P := selectQ V c * heat A T * selectQ V c
  have hh : SemiconjBy (reflection V) A A := reflection_H o J g u
  have ht : reflection V * heat A T = heat A T * reflection V :=
    (hh.smul_right (-1/T)).exp_right
  have hp : reflection V * P = P * reflection V := by
    unfold P
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← reflect_select,
      Matrix.mul_assoc _ (reflection V),ht,← Matrix.mul_assoc _ _ (reflection V),
      Matrix.mul_assoc,← reflect_select,← Matrix.mul_assoc]
  have he : trace (P*X) = -trace (P*X) := by
    calc
      _ = trace (reflection V * (reflection V * (P*X))) := by
        rw [← Matrix.mul_assoc,reflection_square,one_mul]
      _ = _ := by
        rw [← Matrix.mul_assoc (reflection V) P,hp,Matrix.mul_assoc P,hx,
          trace_mul_comm (reflection V),Matrix.mul_assoc P,Matrix.mul_assoc (-X),
          reflection_square,mul_one,mul_neg,trace_neg]
  rw [gibbs_trace]
  exact div_eq_zero_iff.mpr (Or.inl (show trace (P*X) = 0 by linarith only [he]))

end Fluct

end Kondo
