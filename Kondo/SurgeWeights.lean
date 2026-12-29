module

public import Kondo.SurgeClose

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Surge

open Lieb Pinch

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P D R : Op V} {g u T a b d t p q : ℝ} {ω : Probe V}

theorem profile_cost (f : V → ℝ) :
    (∑ i, |f i|)^2 ≤ (Fintype.card V:ℝ)*∑ i, f i^2 := by
  simpa only [one_mul,one_pow,sq_abs,sum_const,card_univ,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1:ℝ)) (fun i => |f i|)

theorem undo {x y s n z c : ℝ} (hc : 0 < c) (hs : 0 < s) (hn : 0 < n) (hf : s^2 ≤ n*z)
    (h : s⁻¹*s⁻¹*x ≤ c*(3*(s⁻¹*s⁻¹*y)+2/n)) :
    x ≤ c*(3*y+2*z) := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (inv_pos.mpr hs))
  rw [sq]
  refine h.trans ?_
  have he : 2/n ≤ s⁻¹*s⁻¹*(2*z) := by field_simp; linarith
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hc.le).trans_eq (by ring)

theorem spin [Nonempty V] [dv : DecidableEq V] {η : V → ℝ} (h : Grid o J g u) (hj : bipartite J η)
    (hu : 0 < u) (ht : 0 < T)
    (hp : 0 < partitionQ (H o J g u) T true) (hq : 0 < partitionQ (H o J g u) T false)
    (f : V → ℝ) :
    let A := H o J g u
    gibbs A T true (M f*M f) ≤ scale u T * (3*gibbs A T false (M f*M f)+2*∑ i, f i^2) := by
  have hd := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i=j))
  subst dv
  by_cases he : ∀ i, f i = 0
  · simp [M,he]
  push Not at he
  obtain ⟨i,hi⟩ := he
  have hf : 0 < ∑ i, |f i| :=
    sum_pos' (fun i _ => abs_nonneg (f i)) ⟨i,mem_univ _,abs_pos.mpr hi⟩
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g u h.symm)
  have hh := compare h hj (profile L h hf) hu ht hp hq
  simp only [density,smul_mul_assoc,mul_smul_comm,smul_smul,map_smul,smul_eq_mul] at hh
  exact undo (scale_positive hu ht) hf (by positivity : 0 < (Fintype.card V:ℝ))
    (profile_cost f) hh

theorem cubic (m : ℕ) (hg : 0 ≤ g) (hu : 0 < u) (hc : 3*g/4+u/2 ≤ 1) (ht : 0 < T)
    (f : Cube m → ℝ) :
    let A := H (ordering _) (cubeJ m) g u
    gibbs A T true (M f*M f) ≤ scale u T * (3*gibbs A T false (M f*M f)+2*∑ i, f i^2) :=
  spin (Pinch.cubic m hg hu.le hc) (cube_bip m) hu ht (Fluct.zero_pos hg hu.le ht true m)
    (Fluct.zero_pos hg hu.le ht false m) f

end Surge

end Kondo
