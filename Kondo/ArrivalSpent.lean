module

public import Kondo.ArrivalLive
public import Kondo.ArrivalSite

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas

variable {X V : Type} {π : X → V} {q s r g u dt T h b d e a M β : ℝ}
  {Z : VertexPoly X} {O : X → Dir → VertexPoly X} {z : Dir} {l : List (Token X)}
  {i j : V} {t : V → ℝ} {x : X} {c : Rates X V}

variable [Fintype X] {σ : Spins π} {S R B : Finset V} {f F : Obs X} {α p : Gas.Tag}
  {W : List (Gas.Field X)} {A : Bool → SpinState X} {ξ : Bool → X → ℝ} {y : Bool}
  {P : Finset V → Obs X → Gas.Tag → ℝ → Prop}

theorem spent_at (hz : PairEstimate q s z Z) (ha : 0 ≤ a) (hT : 0 ≤ T)
    (ht : ∀ j, 0 ≤ t j) (tr : Travels π σ t P) (hf : P S f (axis z) T)
    (hb : ∀ {S f T}, P S f 0 T → |A y f W| ≤ a * vol S * T)
    (k : Key (Gas.Field X) (Token X)) (hk : k ∈ (spentPair Z).support) :
    |A y (attach k.1 f) (k.2++W)| ≤ a * vol S *
      (T * unitCost 16 1 k + 4^k.1.length * visits π t k.1) := by
  rw [spentPair,Finsupp.support_filter] at hk
  rcases k with ⟨l,Y⟩
  have hy : Y = [] := (mem_filter.mp hk).2
  subst Y
  have hh := hz.charge l (Finsupp.mem_support_iff.mp (mem_filter.mp hk).1)
  have hp := travel_attach tr hf l
  rw [hh,tag_self] at hp
  have hv := vol_pos S
  have ht' : 0 ≤ visits π t l := hits_nn (fun _ => ht _) _
  refine (hb hp).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (touched_vol π l S) ha)
    (add_nonneg hT ht')).trans ?_
  simp only [unitCost,one_pow,mul_one]
  calc
    _ = a*vol S*(T*4^l.length + 4^l.length*visits π t l) := by ring
    _ ≤ _ := by gcongr; norm_num

variable [Fintype V]

theorem spent_bound (hz : PairEstimate q s z Z) (ha : 0 ≤ a) (hT : 0 ≤ T)
    (ht : ∀ j, 0 ≤ t j) (tr : Travels π σ t P) (hf : P S f (axis z) T)
    (hb : ∀ {S f T}, P S f 0 T → |A y f W| ≤ a * vol S * T) :
    |probePair (A y) (spentPair Z) f W| ≤ a * vol S *
      (T * (2^22/q) + ∑ j, arrivals π Z j * t j) := by
  have hv := vol_pos S
  refine (evalF_abs _ (spent_at hz ha hT ht tr hf hb)).trans ?_
  rw [budgetF_mul,budgetF_plus,budgetF_mul,arrivals_eval]
  gcongr
  exact hz.spent

end Reduction

end Kondo
