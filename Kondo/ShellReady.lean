module

public import Kondo.ShellDiameter
public import Kondo.MeshEvent

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

open Kondo.DOS

variable {m n : ℕ} {dt T s t r e a x : ℝ} {E : Levels (oneBody (cubeJ m))}

theorem negligible {V : Type} [Fintype V] (w : V → ℝ → ℝ)
    (h : ∀ k, Tendsto (w k) (𝓝[≠] 0) (𝓝 0)) (ha : 0 < a) :
    ∀ᶠ d in 𝓝[≠] (0:ℝ), (Fintype.card V:ℝ) * (∑ k, w k d) ≤ a := by
  have hp : Tendsto (fun d => (Fintype.card V:ℝ) * (∑ k, w k d)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_finsetSum univ (fun k _ => h k)).const_mul (Fintype.card V:ℝ)
  exact (hp.eventually_lt_const ha).mono fun _ h => h.le

theorem grid_local (E : Levels (oneBody (cubeJ m))) (ht : 0 < T) :
    ∀ᶠ d in 𝓝[≠] (0:ℝ), (∀ k, Near d (E.e k)) ∧ d ≤ 1 ∧
      ∀ (n : ℕ) [NeZero n], 0 < d → (n:ℝ)*d = 1/T →
        ∀ x, Close (clockD m n d) (hop m n) (actual E n d T)
          (diagonal (meshDist d x)) d := by
  have hp := one_div_pos.mpr (boxSize_pos m ht)
  filter_upwards [fine_grid E ht,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    negligible _ (fun k => err_limit (1/T) (E.e k)) hp,
    negligible _ (fun k => lag_limit (1/T) (E.e k)) hp] with d hd he hm hv
  refine ⟨hd.1,le_of_lt he,?_⟩
  intro n _ hd' hn x
  refine ⟨hd.2 n hd' hn,?_,?_⟩
  · let A := (clockD m n d + hop m n) * actual E n d T
    have hu : schur (A-1) ≤ 1/boxSize m T := by
      unfold A clockD hop actual spatial
      rw [← modal_along E,← modal_across _ E,modal_add,modal_mul,← modal_one E,modal_sub]
      exact (modal_schur E _ (fun k => line_error ht hd' hn (E.e k))).trans hm
    have hz := diameter_comm hd' hn ht x hu
    have eq : ∀ Z : Matrix (Fin n × Cube m) (Fin n × Cube m) ℝ,
        comm Z (A-1) = comm Z A := by
      intro Z
      rw [comm,comm,mul_sub,sub_mul,one_mul,mul_one];abel
    rw [eq] at hz
    exact hz
  apply diameter_comm hd' hn ht
  rw [clockD,actual,← modal_along E,modal_mul,modal_smul]
  exact (modal_schur E _ (fun k => line_lag ht hd' hn (E.e k))).trans hv

end Mesh

end Kondo
