module

public import Kondo.ArrivalRough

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

theorem ChargedBound.flash (h : ChargedBound A σ c r e M) (hu : Majorant A σ r e M)
    (hr : 0 < r) (hm : 0 ≤ M) (hα : α ≠ 0) (y : Bool) (hw : (-1:ℝ)^W.length = e)
    (hf : Gas.flash c σ B α S f 0 T) : |A y f W| ≤ M*r^W.length * vol S * T := by
  have hv := vol_pos S
  rcases hf with ⟨hg,hT|⟨R,hd,rfl,hq,hT⟩⟩
  · exact (hu y hg hw).trans (le_mul_of_one_le_right (by positivity) hT)
  rw [add_zero] at hq
  exact (h y hd hg hα hq hw).trans (by gcongr)

theorem ChargedBound.reset (h : ChargedBound A σ c r e M) (k : Stable c π r)
    (hm : 0 ≤ M) (y : Bool) (hw : (-1:ℝ)^W.length = e)
    (hd : Disjoint R B) (hf : Gas.Good σ (R ∪ B) f)
    (hα : α ≠ 0) (hq : Charged π R α f) (hi : i ∈ R) :
    |A y (resetSite σ i f) W| ≤ M*r^W.length * vol ((R ∪ B).erase i) * price c B R := by
  have he : (R ∪ B).erase i = (R.erase i) ∪ B := by
    have hn : i ∉ B := disjoint_left.mp hd hi
    ext j
    by_cases hj : j = i <;> simp [hj,hn]
  have hg := hf.resetSite i
  rw [he] at hg ⊢
  have hr := k.pos
  have hv := vol_pos (R.erase i ∪ B)
  refine (h y (Disjoint.mono_left (erase_subset i R) hd) hg hα (hq.reset σ i) hw).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => (k.toll_pos _ _).le

end Reduction

end Kondo
