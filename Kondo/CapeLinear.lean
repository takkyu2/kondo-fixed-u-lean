module

public import Kondo.CapeTune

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

variable {p : ℝ}

open Kondo.Readout Kondo.OrderingField

variable {V : Type} [Fintype V] {A : Op V} {ω : Op V →ₗ[ℝ] ℝ} {f w : V → ℝ}
  {x y h a b t r g u T : ℝ} {m : ℕ}

open Kondo.Thermo

theorem limit_weight [dv : DecidableEq V] {η : V → ℝ}
    (law : FiniteLaw A η) (ha : Aᵀ = A) (c : Bool)
    (hr : partitionQ A T false ≤ ((Fintype.card V:ℝ)+1)*partitionQ A T true)
    (H : Mild (gibbs A T false) g p) (hf : ∀ i, |f i| ≤ 1)
    (ht : 0 < t) (hl : t ≤ 2^22*g) (he : p*t^2*(Fintype.card V:ℝ) ≤ r)
    (hh : Real.log ((Fintype.card V:ℝ)+1) ≤ r) :
    gibbs A T c (diagonal fun z => Real.exp (2*t*Readout.value f z - 2*r)) ≤ 1 := by
  have hd := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i=j))
  subst dv
  have hh' := (Real.log_le_iff_le_exp (by positivity)).mp hh
  have he' := Fluctuation.sector law ha c hr (fun _ => (Real.exp_pos _).le)
    (H.generate (Fluctuation.law_state law ha T false) hf ht hl he)
  have he'' := mul_le_mul_of_nonneg_left (he'.trans hh') (Real.exp_pos (-r)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero,adjusted,map_smul,smul_eq_mul,
    ← mul_assoc,← Real.exp_add,show -r + -r = -(2*r) by ring] at he''
  rw [adjusted,map_smul,smul_eq_mul]
  exact he''

end Impulse

end Reduction

end Kondo
