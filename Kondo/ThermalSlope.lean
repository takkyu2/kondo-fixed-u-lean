module

public import Kondo.ThermoTangent
public import Kondo.EntropyQ

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Thermo

variable {V : Type} [Fintype V] {A B : Op V} {T S : ℝ}

def amount (L : Levels A) (T : ℝ) : ℝ :=
  ∑ i, mass L T i * (-Real.log (mass L T i))

theorem entropy_range (L : Levels A) (ha : Aᵀ = A) (T : ℝ) :
    amount L T ∈ Set.Icc (0:ℝ) (Fintype.card V * Real.log 8) := by
  have hn (i) := (mass_pos L ha T i).le
  have hs := mass_sum L ha T
  constructor
  · refine sum_nonneg (fun i _ => mul_nonneg (hn i) (neg_nonneg.mpr ?_))
    exact Real.log_nonpos (hn i) ((single_le_sum (fun j _ => hn j) (mem_univ i)).trans hs.le)
  rw [← spin_card_log]
  refine finite_entropy hn hs (e:=fun i => -Real.log (mass L T i)) ?_
  intro i
  rw [Real.exp_neg,Real.exp_log (mass_pos L ha T i),mul_inv_cancel₀ (mass_pos L ha T i).ne']

theorem temperature_shift (L : Levels A) (T S : ℝ) (B : Op V) :
    action L (mass L T) B S = action L (mass L T) B T + (T-S)*amount L T := by
  rw [amount,action,action,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem joint_tangent (L : Levels A) (ha : Aᵀ = A) (hb : Bᵀ = B)
    (ht : 0 < T) (hs : 0 < S) :
    free B S ≤ free A T + gibbs A T false (B-A) + (T-S)*amount L T := by
  obtain ⟨R⟩ := Levels.exists_of_symm hb
  have he := compare L R hb hs _ (mass_pos L ha T)
  rwa [mass_sum L ha,sub_self,mul_zero,one_mul,zero_add,temperature_shift,action_eq L ha ht] at he

theorem plane (ha : Aᵀ = A) (ht : 0 < T) :
    ∃ r ∈ Set.Icc (0:ℝ) (Fintype.card V * Real.log 8), ∀ S : ℝ, 0 < S →
      ∀ B : Op V, Bᵀ = B → free B S ≤ free A T + gibbs A T false (B-A) + (T-S)*r := by
  obtain ⟨L⟩ := Levels.exists_of_symm ha
  exact ⟨amount L T,entropy_range L ha T,fun _ hs _ hb => joint_tangent L ha hb ht hs⟩

end Thermo

end Kondo
