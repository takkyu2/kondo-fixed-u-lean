module

public import Kondo.ArrivalContrast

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

variable {X I : Type} {dt T u g s q δ : ℝ} {φ : X → ℝ} {L : List X}
  {F R K : Gas.Field X → Gas.Field X → ℝ}
  {O : X → Dir → VertexPoly X} {V : Gas.Field X → VertexPoly X}

variable {A B : SpinState X} {F₀ : Obs X} {η a : ℝ}

def normalized (A : SpinState X) (F₀ : Obs X) := (A F₀ [])⁻¹ • A

theorem contrast_nil (A B : SpinState X) (F₀ f : Obs X) (a : ℝ) :
    contrast a (normalized A F₀) (normalized B F₀) false f [] =
      a * (A f [] / A F₀ [] - B f [] / B F₀ []) := by
  simp [contrast,normalized,div_eq_inv_mul]

theorem contrast_unit (ha : A F₀ [] ≠ 0) (hb : B F₀ [] ≠ 0) (a : ℝ) (y : Bool) :
    |contrast a (normalized A F₀) (normalized B F₀) y F₀ []| ≤ 1 := by
  cases y
  · simp [contrast_nil,ha,hb]
  simp [contrast,normalized,ha]

variable [Fintype X]

theorem ExactState.contrast (ha : ExactState dt K V A) (hb : ExactState dt K V B)
    (a : ℝ) (y : Bool) : ExactState dt K V (Reduction.contrast a A B y) := by
  cases y
  · exact (ha.sub hb).scale _
  exact ha

theorem spin_contrast {b : ℝ} {π : X → I} (ha : ExactState dt K V A) (hb : ExactState dt K V B)
    (hA : SlotRule A O dt g φ) (hB : SlotRule B O dt g 0)
    (hd : 0 < dt) (hb' : 0 < b) (hη : 0 < η) (hηb : η ≤ b)
    (he : ∀ i, (∑ x ∈ slots π i, |φ x|) ≤ ∑ _x ∈ slots π i, dt*η) :
    SpinResponse π (contrast (b/η) A B) O dt g b (contrastField (b/η) φ) := by
  refine ⟨fun y => (ha.contrast hb _ y).skew,?_,contrast_used hA hB _⟩
  intro y i
  cases y
  · simp only [contrastField,Bool.false_eq_true,ite_false,abs_mul,
      abs_of_pos (by positivity : 0 < b/η),← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (he i) (by positivity : 0 ≤ b/η)).trans_eq ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by field_simp
  exact (he i).trans (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left hηb hd.le)

end Reduction

end Kondo
