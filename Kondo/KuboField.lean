module

public import Kondo.KuboSpin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Kubo

open Reduction.SectorField OrderingField Tiling

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {T g u h : ℝ} {c : Bool} {m : ℕ}

theorem hs (hj : ∀ i j, J i j = J j i) (o : V → ℕ) (g u h : ℝ) (f : V → ℝ) :
    (H o J g u-h • M f)ᵀ = H o J g u-h • M f := by
  rw [transpose_sub,H_trans _ _ _ _ hj,transpose_smul,OrderingField.trans]

theorem charged (o : V → ℕ) (J : V → V → ℝ) (g u h : ℝ) (f : V → ℝ) :
    totalQ V*(H o J g u-h • M f) = (H o J g u-h • M f)*totalQ V := by
  rw [Matrix.mul_sub,Matrix.sub_mul,charge_H,mul_smul_comm,smul_mul_assoc,M_Q]

theorem commute (A X : Op V) (h : ℝ) : comm (A-h • X) X = comm A X := by
  rw [comm,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,sub_sub_sub_cancel_right,comm]

theorem measure [dv : DecidableEq V] (hj : ∀ i j, J i j = J j i) (hg : 0 ≤ g) (ht : 0 < T)
    (f : V → ℝ) (hz : 0 < partitionQ (H o J g u-h • M f) T c) :
    let A := H o J g u
    let ω := gibbs (A-h • M f) T c
    let r := field A (M f) T c
    HasDerivAt r (deriv r h) h ∧
      ω (M f*M f) - r h ^ 2 - T*deriv r h ∈ Set.Icc (0:ℝ) (g*(∑ i, f i^2)/(24*T)) := by
  have hd := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i=j))
  subst dv
  have hs' := hs hj o g u h f
  have hr := derivative ht (charge_H _ _ _ _) (M_Q f) hz
  have he := differ hs' (OrderingField.trans f) (charged o J g u h f) (M_Q f) hz
  have hx := f_sum_bound o J g u f hg (Fluct.active hs' hz)
  rw [commute] at he
  have hv := he.2.2.trans (div_le_div_of_nonneg_right hx (by positivity : 0 ≤ 12*T))
  dsimp only
  rw [hr.deriv,mul_div_cancel₀ _ ht.ne',sub_sub_sub_cancel_right]
  exact ⟨hr,sub_nonneg.mpr he.2.1,hv.trans_eq (by field_simp;ring)⟩

end Kubo

end Kondo
