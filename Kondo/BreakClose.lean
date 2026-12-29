module

public import Kondo.BreakShift

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Impulse

open Kondo.Gas Kondo.DOS

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ} {w : V → ℝ} {g u h a dt : ℝ}
  {m n : ℕ} {E : Levels (oneBody J)}

def mass (o : V → ℕ) (J : V → V → ℝ) (g u T : ℝ) :=
  Tied.scale V u T * trace (heat (H o J g u) T) / trace (heat (kinetic o J) T)

theorem mass_pos (o : V → ℕ) (hj : ∀ i j, J i j = J j i) (g u T : ℝ) :
    0 < mass o J g u T :=
  div_pos (mul_pos (Real.exp_pos _) (Thermo.positive (H_trans o J g u hj) T))
    (Thermo.positive (kinetic_trans o J hj) T)

theorem value_limit (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (ht : 0 < T)
    (E : Levels (oneBody J)) (w : V → ℝ) (g u a : ℝ) (U : V → Mono) :
    Tendsto (fun n => val E w g u T a n U) atTop
      (𝓝 (mass o J g u T * gibbs (H o J g u) T false (Gas.packet U * twist w a))) := by
  have he : Continuous (fun X : Op V => trace (X*Gas.packet U)) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    fun_prop
  have hh := (he.continuousAt.tendsto.comp (slices_limit o J w g u a ht)).div_const
    (trace (heat (kinetic o J) T))
  simp only [Function.comp_def,smul_mul_assoc,trace_smul,smul_eq_mul] at hh
  simp only [value_trace ho hj ht,gibbs,partitionQ,LinearMap.coe_mk,AddHom.coe_mk,
    selectQ,Bool.false_eq_true,ite_false,one_mul,mul_one,mass]
  convert hh using 2
  rw [mul_assoc,Matrix.trace_mul_comm (twist w a),mul_assoc]
  have hn := (Thermo.positive (H_trans o J g u hj) T).ne'
  field_simp

end Impulse

end Reduction

end Kondo
