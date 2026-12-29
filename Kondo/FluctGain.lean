module

public import Kondo.FluctLinear

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Fluct

open OrderingField Thermo Reduction.SectorField Tiling

variable {V : Type} [Fintype V] {A B D : Op V} {c : Bool} {T : ℝ}

variable {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ} {a g u h s : ℝ}

theorem active (ha : Aᵀ = A) (hp : 0 < partitionQ A T c) : State (gibbs A T c) := by
  obtain ⟨L⟩ := Levels.exists_of_symm ha
  constructor
  · rw [L.gibbs_eq,mul_one,select_sq,← L.part_eq,div_self hp.ne']
  constructor
  · intro X
    have he : selectQ V c * Xᵀ * selectQ V c = (selectQ V c * X * selectQ V c)ᵀ := by
      rw [transpose_mul,transpose_mul,select_t,Matrix.mul_assoc]
    rw [L.gibbs_eq,L.gibbs_eq,he,L.rep_trans]
    simp only [transpose_apply]
  intro X
  have he : selectQ V c * (Xᵀ * X) * selectQ V c = (X * selectQ V c)ᵀ * (X * selectQ V c) := by
    simp only [transpose_mul,select_t,Matrix.mul_assoc]
  rw [L.gibbs_eq,he]
  refine div_nonneg (sum_nonneg (fun i _ => mul_nonneg (Real.exp_pos _).le ?_)) hp.le
  rw [L.sample]
  exact (L.sample_state i).2.2 _

theorem gain (o : V → ℕ) (J : V → V → ℝ) (g u T : ℝ) (c : Bool) (η : V → ℝ)
    (a s : ℝ) (hw : State (gibbs (H o J g u) T c)) :
    let ω := gibbs (H o J g u) T c
    let D := linear η a s
    ω (D*D) = a^2+s^2*ω (M η*M η) ∧ ω (D*M η*D) = 2*a*s*ω (M η*M η) := by
  have hz := odd o J g u T c (M η) (reflection_M η)
  have hc := odd o J g u T c (M η*M η*M η) (by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,reflection_M,
      Matrix.mul_assoc (-M η),reflection_M,← Matrix.mul_assoc (-M η),
      Matrix.mul_assoc _ (reflection V),reflection_M]
    simp only [neg_mul,mul_neg,neg_neg,Matrix.mul_assoc])
  simp only [linear,add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,map_add,
    map_smul,smul_eq_mul,hw.1,hz,hc]
  constructor <;> ring

end Fluct

end Kondo
