module

public import Kondo.GibbsQ
public import Kondo.AbsMin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

variable {V : Type} [Fintype V] {A : Op V} {η : V → ℝ} {ω : Op V →ₗ[ℝ] ℝ}

theorem raw_limit (L : Levels A) (i : Config V) :
    Tendsto (fun t => L.raw t i) (𝓝[>] (0:ℝ)) (𝓝 (L.raw 0 i)) := by
  rcases (L.bottom_le i).eq_or_lt with h|h
  · simp [Levels.raw,← h]
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.mpr h))
  have hz : L.raw 0 i = 0 := by simp [Levels.raw,h.ne']
  rw [hz]
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Function.comp_apply,Levels.raw,ite_eq_right (ne_of_gt ht),div_eq_mul_inv]

theorem equilibrium_limit (L : Levels A) (X : Op V) :
    Tendsto (fun t => L.equilibrium t X) (𝓝[>] (0:ℝ)) (𝓝 (L.equilibrium 0 X)) := by
  have hd := tendsto_finsetSum univ (fun i _ => raw_limit L i)
  exact tendsto_finsetSum univ (fun i _ =>
    ((raw_limit L i).div hd (L.raw_sum 0).ne').mul_const (L.rep X i i))

theorem cool (ha : Aᵀ = A) (h : FiniteLaw A η) (hw : Ground A ω) (X : Op V) :
    Tendsto (fun t => gibbs A t false X) (𝓝[>] (0:ℝ)) (𝓝 (ω X)) := by
  obtain ⟨L⟩ := Levels.exists_of_symm ha
  obtain ⟨hx,hy⟩ := (h.2 ω hw).1 _ (L.state 0)
  have hh := hy (le_antisymm (L.minimal _ hw.1.1) hx)
  have he := equilibrium_limit L X
  rw [hh] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [L.grand_eq ht]

end Bragg

end Kondo
