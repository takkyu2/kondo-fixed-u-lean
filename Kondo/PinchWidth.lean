module

public import Kondo.PinchJump

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pinch

open Lieb

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P : Op V} {g u T a b t : ℝ} {ω : Probe V}

def ceiling (T : ℝ) := 2 * Real.sqrt (32 * Lieb.cost) * margin T

theorem ceiling_pos (T : ℝ) : 0 < ceiling T := by
  have := margin_pos T
  have := Lieb.cost_pos
  unfold ceiling
  positivity

/-- Anti-concentration for the symmetric thermal state. -/
theorem upper [Nonempty V] (h : Grid o J g u)
    (hp : 0 < partitionQ (H o J g u) T true)
    (hq : 0 < partitionQ (H o J g u) T false) :
    fraction (H o J g u) T * Real.sqrt (Fintype.card V) ≤ ceiling T := by
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans _ _ _ _ h.symm)
  have h0 := Lieb.cost_pos
  have hs := square L h hp hq
  apply le_of_sq_le_sq _ (ceiling_pos _).le
  rw [ceiling,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (Fintype.card V:ℝ))
  nlinarith

theorem lower [Nonempty V] (h : Grid o J g u) {η : V → ℝ} (hj : bipartite J η)
    (hu : 0 < u) (ht : 0 < T) (hq : 0 < partitionQ (H o J g u) T false) :
    1 ≤ Bell.scale u T * (fraction (H o J g u) T * Real.sqrt (Fintype.card V)) := by
  have hb := Bell.conditioned h.inj h.symm hj h.pos hu ht η
    (w := fun _ => 1) (fun _ => zero_le_one)
  have he : Measurement.spin_test η (fun _ => 1) = 1 := Matrix.diagonal_one
  dsimp only at hb
  rw [he,mul_one] at hb
  have ha : trace (heat (H o J g u) T) = partitionQ (H o J g u) T false :=
    Warm.partition _ _
  rw [ha] at hb
  apply le_of_mul_le_mul_right _ hq
  rw [one_mul,fraction]
  convert hb using 1
  unfold partitionQ at *
  field_simp

theorem scale_pos (hu : 0 < u) (ht : 0 < T) : 0 < Bell.scale u T := by
  unfold Bell.scale
  positivity

end Pinch

end Kondo
