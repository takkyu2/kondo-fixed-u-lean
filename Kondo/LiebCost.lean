module

public import Kondo.LiebRate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Lieb

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y : Op V} {g u T a b t p q d : ℝ}

/-- Uniform incident strength. The constants allow the cubic hopping and positive
onsite couplings with 3g/4 + u/2 at most one. -/
structure Grid (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) : Prop where
  inj : Function.Injective o
  symm : ∀ i j, J i j = J j i
  diag : ∀ i, J i i = 0
  row : ∀ i, ∑ j, |J i j| ≤ 6
  pos : 0 ≤ g
  rep : 0 ≤ u
  cost : 3*g/4+u/2 ≤ 1

theorem ins {S : Finset V} (hs : S.card ≤ 2) (hc : Confined o S X)
    (hi : Inside o S X) (hx : Cap X 2) : Local o 1 X := by
  refine ⟨abs_one,hx,S,hs,hc,fun i h s => ?_⟩
  rw [bracket,one_smul,sub_eq_zero]
  exact hi i h true _ (lower_odd s)

theorem local_bond (ho : Function.Injective o) {i j : V} (h : i ≠ j) :
    Local o 1 (bond o i j) :=
  ins (by simp [h]) (Confined.bond_term o i j) (inside_bond ho i j) (cap_bond ho h)

theorem Grid.local_site (h : Grid o J g u) (i : V) :
    Local o 1 (atSite i (vertex g u)) :=
  ins (by simp) (Confined.put (o := o) (even_graded (vertex_even g u)) (mem_singleton_self i))
    (Inside.site h.inj (vertex_even g u) (mem_singleton_self i))
    ((cap_vertex i h.pos h.rep).mono (h.cost.trans (by norm_num)))

open LocalCost

theorem Grid.kinetic_cost (h : Grid o J g u) {S : Finset V} (hx : Confined o S X)
    {φ : Probe V} (hd : 0 ≤ d) (hf : ∀ Y, Local o 1 Y → |φ (comm Y X)| ≤ d) :
    |φ (comm (kinetic o J) X)| ≤ 6*S.card*d := by
  have hw (i j : V) : |φ (comm ((J i j/2) • bond o i j) X)| ≤
      (LocalCost.hits S i (J i j) + LocalCost.hits S j (J i j))*(d/2) := by
    have hn := LocalCost.hits_nn S i (J i j)
    have hm := LocalCost.hits_nn S j (J i j)
    rw [comm_smul,map_smul,smul_eq_mul,abs_mul]
    by_cases hj : Disjoint S {i,j}
    · rw [hx.vanish (inside_bond h.inj _ _) hj,map_zero,abs_zero,mul_zero]
      positivity
    by_cases he : i = j
    · subst j
      simp [h.diag,LocalCost.hits]
    have ht : |J i j| ≤ LocalCost.hits S i (J i j) + LocalCost.hits S j (J i j) := by
      by_cases hi : i ∈ S
      · rw [show LocalCost.hits S i (J i j) = |J i j| by simp [LocalCost.hits,hi]]
        exact le_add_of_nonneg_right hm
      have hh : j ∈ S := by by_contra hn; exact hj (by simp [hi,hn])
      simp [LocalCost.hits,hi,hh]
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_mul_eq_mul_div,← mul_div_assoc]
    gcongr
    exact hf _ (local_bond h.inj he)
  rw [kinetic_bond o h.symm]
  simp only [comm_sum,map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hw i j)).trans ?_)
  simp only [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (hit_cost S h.symm h.row)
    (by positivity : 0 ≤ d/2)).trans_eq (by ring)

theorem Grid.cost_bound (h : Grid o J g u) (hx : Local o p X)
    {φ : Probe V} (hd : 0 ≤ d) (hf : ∀ Y, Local o 1 Y → |φ (comm Y X)| ≤ d) :
    |φ (comm (H o J g u) X)| ≤ 14*d := by
  obtain ⟨_,_,S,hs,hx,_⟩ := hx
  have he : comm (H o J g u) X = comm (kinetic o J) X +
      ∑ i ∈ S, comm (atSite i (vertex g u)) X := by
    have ha (A B : Op V) : comm (A+B) X = comm A X + comm B X := by
      simp only [comm,Matrix.add_mul,Matrix.mul_add]
      abel
    rw [H,ha,comm_sum]
    congr 1
    symm
    apply sum_subset (subset_univ S)
    intro i _ hi
    exact hx.vanish (Inside.site h.inj (vertex_even _ _) (mem_singleton_self i))
      (disjoint_singleton_right.mpr hi)
  rw [he,map_add,map_sum]
  refine (abs_add_le _ _).trans ((add_le_add (h.kinetic_cost hx hd hf)
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hf _ (h.local_site i)))).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hs' : (S.card:ℝ) ≤ 2 := by exact_mod_cast hs
  nlinarith

end Lieb

end Kondo
